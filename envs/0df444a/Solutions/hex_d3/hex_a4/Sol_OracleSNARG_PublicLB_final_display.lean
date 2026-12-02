-- Prove2me | solution 1 for OracleSNARG.PublicLB.final_display
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:48:22.404956+00:00
-- url     : https://prove2.me/submissions/2c401711-eaa5-4396-884a-9d1ad8554f0a

import Mathlib
import Definitions.hex_11.hex_8b.Def_OWFLocalDesc_Negligible
import Definitions.hex_47.hex_c2.Def_OracleSNARG_PublicLB_Majority
import Definitions.hex_fa.hex_ba.Def_OracleSNARG_PublicLB_Algorithms
import Definitions.hex_23.hex_80.Def_OracleSNARG_PublicLB_Scheme
import Definitions.hex_05.hex_39.Def_OracleSNARG_PublicLB_ProofObjects
import Theorems.hex_38.hex_fa.Thm_OracleSNARG_PublicLB_equation_4
import Theorems.hex_c7.hex_f5.Thm_OracleSNARG_PublicLB_pairwise_bound
import Theorems.hex_c3.hex_09.Thm_OracleSNARG_PublicLB_accepts_false_statement

section
set_option autoImplicit false

namespace OracleSNARG.Dev.Core
open OracleSNARG.PublicLB

theorem queries_length_le {α : Type} (t : QTree α) (O : Oracle) :
    (t.queries O).length ≤ t.depth := by
  induction t with
  | leaf a => simp [QTree.queries, QTree.depth]
  | query u k ih =>
    simp only [QTree.queries, QTree.depth, List.length_cons]
    have := ih (O u)
    have h2 : (k (O u)).depth ≤ max (k false).depth (k true).depth := by
      cases O u
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega

theorem pairEnc_inj {x y : List Bool} {i j : ℕ} (h : pairEnc x i = pairEnc y j) :
    x = y ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [pairEnc] using h
    | succ j => simp [pairEnc, List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [pairEnc, List.replicate_succ] at h
    | succ j =>
      simp only [pairEnc, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih (j := j) (by simpa [pairEnc] using h)
      exact ⟨this.1, by omega⟩

theorem xcrs_length (n : ℕ) {c : List Bool} (h : c.length < n) : (xcrs n c).length = n := by
  simp [xcrs]; omega

theorem toVec_inj (n : ℕ) {x y : List Bool} (hx : x.length = n) (hy : y.length = n)
    (h : toVec n x = toVec n y) : x = y := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have := congrFun h ⟨i, by omega⟩
  simpa [toVec, List.getD_eq_getElem?_getD, h1, h2] using this

theorem bset_encard_le (S : Scheme) (n N : ℕ → ℕ) (lam : ℕ) (ℓ : ℕ)
    (hV : ∀ crs x π, (S.verifier lam crs x π).depth ≤ ℓ) (crs : List Bool)
    (r : Fin (S.prover lam).coins → Bool) :
    (Bset S n N lam crs r).encard ≤ (ℓ : ℕ∞) := by
  classical
  have hlen : ((verifierRun S n lam crs r).queries O1).length ≤ ℓ :=
    le_trans (queries_length_le _ _) (hV _ _ _)
  let f : List Bool → List Bool := fun u =>
    if hh : ∃ i, i < N lam ∧ pairEnc u i ∈ Qset S n lam crs r then pairEnc u hh.choose else u
  have hf : Set.InjOn f (Bset S n N lam crs r) := by
    intro u hu v hv huv
    have hu' : ∃ i, i < N lam ∧ pairEnc u i ∈ Qset S n lam crs r := hu.2.2
    have hv' : ∃ i, i < N lam ∧ pairEnc v i ∈ Qset S n lam crs r := hv.2.2
    simp only [f, dif_pos hu', dif_pos hv'] at huv
    exact (pairEnc_inj huv).1
  have hsub : f '' Bset S n N lam crs r ⊆ ↑((verifierRun S n lam crs r).queries O1).toFinset := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ∃ i, i < N lam ∧ pairEnc u i ∈ Qset S n lam crs r := hu.2.2
    simp only [f, dif_pos hu']
    simpa [Qset] using hu'.choose_spec.2
  calc (Bset S n N lam crs r).encard = (f '' Bset S n N lam crs r).encard := (hf.encard_image).symm
    _ ≤ (↑((verifierRun S n lam crs r).queries O1).toFinset : Set (List Bool)).encard :=
        Set.encard_le_encard hsub
    _ = (((verifierRun S n lam crs r).queries O1).toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (ℓ : ℕ∞) := by
        exact_mod_cast le_trans (List.toFinset_card_le _) hlen

end OracleSNARG.Dev.Core
end

section
set_option autoImplicit false
open Classical

namespace OracleSNARG.Dev.Fd
open OracleSNARG.PublicLB

theorem final_apply (S : Scheme) (n N : ℕ → ℕ) (lam : ℕ) {k : ℕ} (H : PMF (Hash (n lam) k)) :
    finalExp S n N lam H true = ∑' h, H h * ∑' r, (PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool)) r *
      ∑' crs, (S.gen lam) crs * (if (C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
        (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true) then 1 else 0) := by
  have : finalExp S n N lam H = PMF.bind H (fun h => PMF.bind (PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool)) (fun r => PMF.bind (S.gen lam) (fun crs => PMF.pure (decide (C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
    (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true))))) := rfl
  rw [this]
  simp only [PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr (fun h => ?_); congr 1
  refine tsum_congr (fun r => ?_); congr 1
  refine tsum_congr (fun crs => ?_); congr 1
  simp only [eq_comm (a := true), decide_eq_true_eq]

theorem eq4_apply (S : Scheme) (n : ℕ → ℕ) (lam : ℕ) :
    eq4Exp S n lam true = ∑' crs, (S.gen lam) crs * ∑' r, (PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool)) r *
      (if (verifierRun S n lam crs r).eval O1 = true then 1 else 0) := by
  have : eq4Exp S n lam = PMF.bind (S.gen lam) (fun crs => PMF.bind (PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool)) (fun r => PMF.pure ((verifierRun S n lam crs r).eval O1))) := rfl
  rw [this]
  simp only [PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr (fun crs => ?_); congr 1
  refine tsum_congr (fun r => ?_); congr 1
  by_cases hb : (verifierRun S n lam crs r).eval O1 = true <;> simp [hb]

end OracleSNARG.Dev.Fd
end

section
set_option autoImplicit false
open Classical

namespace OracleSNARG.PublicLB
open OracleSNARG.PublicLB OracleSNARG.Dev.Core OracleSNARG.Dev.Fd

theorem chk_final_display (n N ℓ k : ℕ → ℕ) (S : Scheme) (hn : PolyBounded n)
    (hodd : ∀ lam, Odd (N lam))
    (hV : ∀ lam crs x π, (S.verifier lam crs x π).depth ≤ ℓ lam)
    (hk : ∀ lam, 2 ^ k lam = 2 * ℓ lam)
    (hℓN : ∀ᶠ lam in Filter.atTop, 8 * ℓ lam ≤ N lam)
    (hcrs : ∀ᶠ lam in Filter.atTop, ∀ crs ∈ (S.gen lam).support, crs.length < n lam)
    (hcompl : AdaptiveComplete n N S)
    (H : ∀ lam, PMF (Hash (n lam) (k lam))) (hH : ∀ lam, IsPairwiseIndep (H lam)) :
    ∃ ν : ℕ → ℝ, OWFLocalDesc.Negligible ν ∧
      ∀ lam : ℕ, (1 - ν lam) / (4 * (ℓ lam : ℝ)) ≤ (finalExp S n N lam (H lam) true).toReal := by
  obtain ⟨ν, hν, hν4⟩ := OracleSNARG.PublicLB.equation_4 n N S hn hodd hcrs hcompl
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 (hℓN.and hcrs)
  refine ⟨fun lam => if L0 ≤ lam then ν lam else 1, ?_, ?_⟩
  · intro p hp
    obtain ⟨n0, hn0⟩ := hν p hp
    refine ⟨max n0 L0, fun m hm => ?_⟩
    show (if L0 ≤ m then ν m else 1) ≤ _
    rw [if_pos (le_trans (le_max_right _ _) hm)]
    exact hn0 m (le_trans (le_max_left _ _) hm)
  · intro lam
    by_cases hl : L0 ≤ lam
    swap
    · simp only [if_neg hl, sub_self, zero_div]
      exact ENNReal.toReal_nonneg
    simp only [if_pos hl]
    obtain ⟨hℓN', hcrs'⟩ := hL0 lam hl
    have hℓpos : 0 < ℓ lam := by
      rcases Nat.eq_zero_or_pos (ℓ lam) with h0 | h0
      · have := hk lam; rw [h0] at this; simp at this
      · exact h0
    set q : ℝ := 1 / (4 * (ℓ lam : ℝ)) with hq
    have hq0 : 0 ≤ q := by positivity
    set U := PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool) with hU
    set G := S.gen lam with hG
    -- the per-(crs, r) bound
    have hterm : ∀ crs r, G crs ≠ 0 → (verifierRun S n lam crs r).eval O1 = true →
        ENNReal.ofReal q ≤ (H lam).toOuterMeasure {h | C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
          (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true} := by
      intro crs r hg hacc
      have hc : crs.length < n lam := hcrs' crs ((PMF.mem_support_iff _ _).2 hg)
      have hbf : (Bset S n N lam crs r).Finite :=
        Set.finite_of_encard_le_coe (bset_encard_le S n N lam (ℓ lam) (hV lam) crs r)
      let Bf : Finset (Fin (n lam) → Bool) := hbf.toFinset.image (toVec (n lam))
      have hBcard : Bf.card ≤ ℓ lam := by
        have h1 : Bf.card ≤ hbf.toFinset.card := Finset.card_image_le
        have h2 : ((hbf.toFinset.card : ℕ) : ℕ∞) ≤ (ℓ lam : ℕ∞) := by
          rw [← hbf.encard_eq_coe_toFinset_card]
          exact bset_encard_le S n N lam (ℓ lam) (hV lam) crs r
        exact le_trans h1 (by exact_mod_cast h2)
      have hxB : toVec (n lam) (xcrs (n lam) crs) ∉ Bf := by
        intro hmem
        simp only [Bf, Finset.mem_image, Set.Finite.mem_toFinset] at hmem
        obtain ⟨u, hu, hue⟩ := hmem
        exact hu.2.1 (toVec_inj (n lam) hu.1 (xcrs_length _ hc) hue)
      have hp := (pairwise_bound (n lam) (k lam) (ℓ lam) (hk lam) (H lam) (hH lam) _ Bf hxB hBcard).2
      refine le_trans (ENNReal.ofReal_le_of_le_toReal hp) ?_
      apply MeasureTheory.OuterMeasure.mono
      rintro h ⟨h1, h2⟩
      have hE : EventE S n N lam crs r h := ⟨h1, fun u hu =>
        h2 _ (Finset.mem_image.2 ⟨u, hbf.mem_toFinset.2 hu, rfl⟩)⟩
      obtain ⟨_, hC, hVv⟩ := accepts_false_statement n N ℓ S lam (hV lam) hℓN' crs hc r hacc h hE
      exact ⟨hC, hVv⟩
    -- assemble
    have hμ : ∀ crs r, (H lam).toOuterMeasure {h | C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
          (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true} =
        ∑' h, (H lam) h * (if (C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
          (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true) then 1 else 0) := by
      intro crs r
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr (fun h => ?_)
      by_cases hh : (C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
          (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true)
      · simp [Set.indicator_of_mem (show h ∈ {h | _} from hh), hh]
      · simp [Set.indicator_of_notMem (show h ∉ {h | _} from hh), hh]
    have hfin : finalExp S n N lam (H lam) true =
        ∑' r, ∑' crs, ∑' h, (H lam) h * (U r * (G crs * (if (C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
          (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true) then 1 else 0))) := by
      rw [final_apply]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr (fun r => ?_)
      rw [ENNReal.tsum_comm]
    have he4 : eq4Exp S n lam true =
        ∑' r, ∑' crs, G crs * (U r * (if (verifierRun S n lam crs r).eval O1 = true then 1 else 0)) := by
      rw [eq4_apply]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
    have hge : ENNReal.ofReal q * eq4Exp S n lam true ≤ finalExp S n N lam (H lam) true := by
      rw [hfin, he4, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum (fun r => ?_)
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum (fun crs => ?_)
      have e : ∑' h, (H lam) h * (U r * (G crs * (if (C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
          (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true) then 1 else 0))) =
          (U r * G crs) * (H lam).toOuterMeasure {h | C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
          (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true} := by
        rw [hμ, ← ENNReal.tsum_mul_left]
        refine tsum_congr (fun h => ?_)
        ring
      rw [e]
      by_cases hacc : (verifierRun S n lam crs r).eval O1 = true
      · by_cases hg : G crs = 0
        · simp [hg]
        · have := hterm crs r hg hacc
          simp only [hacc, if_true, mul_one]
          calc ENNReal.ofReal q * (G crs * U r) = U r * G crs * ENNReal.ofReal q := by ring
            _ ≤ _ := by gcongr
      · simp [hacc]
    have hfinne : finalExp S n N lam (H lam) true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have h4ne : eq4Exp S n lam true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have hr := ENNReal.toReal_mono hfinne hge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0] at hr
    have h5 := hν4 lam
    have : (1 - ν lam) / (4 * (ℓ lam : ℝ)) = q * (1 - ν lam) := by rw [hq]; ring
    rw [this]
    calc q * (1 - ν lam) ≤ q * (eq4Exp S n lam true).toReal := mul_le_mul_of_nonneg_left h5 hq0
      _ ≤ _ := hr

end OracleSNARG.PublicLB
end

theorem solution : type_of% @OracleSNARG.PublicLB.chk_final_display := @OracleSNARG.PublicLB.chk_final_display
