-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.ext_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:31:16.55425+00:00
-- url     : https://prove2.me/submissions/40dd1890-409f-46a0-9bbd-fb251599d7b7

import Mathlib
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext
import Theorems.hex_5c.hex_e9.Thm_ProperEqExtensive_PPADRed_EP_rows_poly
import Theorems.hex_fc.hex_94.Thm_ProperEqExtensive_PPADRed_EP_out_poly
import Theorems.hex_6c.hex_ee.Thm_IntConeFPT_lp_oracle_toolkit
import Theorems.hex_a4.hex_c3.Thm_OAI_Optimization_LinearProgramming_Compression_exists_small_rat_feasible
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat

namespace ProperEqExtensive.PPADRed.EPS

open ProperEqExtensive

theorem rat_feasible {k : ℕ} (L : List ((Fin k → ℚ) × ℚ))
    (hne : ∃ x : Fin k → ℝ, ∀ r ∈ L, ∑ j, (r.1 j : ℝ) * x j ≤ (r.2 : ℝ)) :
    ∃ w : Fin k → ℚ, ∀ r ∈ L, r.1 ⬝ᵥ w ≤ r.2 := by
  let A : Matrix (Fin L.length) (Fin k) ℚ := Matrix.of (fun i j => (L.get i).1 j)
  let b : Fin L.length → ℚ := fun i => (L.get i).2
  let B : ℕ := 1 + ∑ i, ((∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den)
  have hB : 1 ≤ B := Nat.le_add_right 1 _
  have hle : ∀ i, (∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den ≤ B := by
    intro i
    have h : (∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den ≤
        ∑ i, ((∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den) :=
      Finset.single_le_sum (f := fun i => (∑ j, ((A i j).num.natAbs + (A i j).den)) +
        (b i).num.natAbs + (b i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h.trans (Nat.le_add_left _ _)
  have hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B := by
    intro i j
    have h1 := hle i
    have h2 : (A i j).num.natAbs + (A i j).den ≤ ∑ j, ((A i j).num.natAbs + (A i j).den) :=
      Finset.single_le_sum (f := fun j => (A i j).num.natAbs + (A i j).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B := by
    intro i
    have h1 := hle i
    omega
  obtain ⟨x, hx⟩ := hne
  have hne' : ∃ x : Fin k → ℝ, Matrix.mulVec (A.map (fun z : ℚ => (z : ℝ))) x ≤ fun i => (b i : ℝ) := by
    refine ⟨x, fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, b, Matrix.of_apply]
    exact hx _ (List.get_mem L i)
  obtain ⟨q, hq, -⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K := ℝ) A b hB hA hb hne'
  refine ⟨q, fun r hr => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  have := hq i
  simpa [Matrix.mulVec, A, b] using this

end ProperEqExtensive.PPADRed.EPS

open ProperEqExtensive ProperEqExtensive.PPADRed in
theorem solution : ∃ P' : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable P' ∧ ∀ (Γ : EFG) (N : ℕ) (z : Fin N → ℚ), (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)).Nonempty → (∃ B : ℝ, ∀ x ∈ Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ), ∀ c, |x c| ≤ B) → ∃ l : List ℚ, (fun c : Fin Γ.dim => ((l.getD c 0 : ℚ) : ℝ)) ∈ Set.extremePoints ℝ (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)) ∧ P' (pairCode Γ.enc (encRatVec z)) = Γ.encProfile (Ext.extOut Γ l) := by
  obtain ⟨R, hR, hRs⟩ := EP.rows_poly
  obtain ⟨O, hO, hOs⟩ := EP.out_poly
  obtain ⟨fopt, fvtx, fimp, -, hfv0, -, hspec⟩ := IntConeFPT.lp_oracle_toolkit
  have hfv : Turing.MultiTapeTM.ComputableInPolyTime fvtx
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList Encoding.encRat) Encoding.encRat)) (Turing.MultiTapeTM.encList Encoding.encRat))
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Encoding.encRat)) := hfv0
  let h : List Bool × List Bool → List Bool := fun p => O (p.1, (fvtx (R p)).2)
  have hh : Turing.MultiTapeTM.ComputableInPolyTime h
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
    have h1 := hfv.comp hR
    have h2 : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List Bool => (fvtx (R p)).2)
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encList Encoding.encRat) := Turing.MultiTapeTM.ComputableInPolyTime.snd' h1
    have h3 : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List Bool => (p.1, (fvtx (R p)).2))
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encList Encoding.encRat)) :=
      Turing.MultiTapeTM.ComputableInPolyTime.pair (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _) h2
    exact hO.comp h3
  obtain ⟨g, hg, hgs⟩ := NadlerCLS.decoder_of_clib h hh
  refine ⟨g, hg, fun Γ N z hne hbd => ?_⟩
  have hT := hspec Γ.dim (Ext.extRows Γ (Ext.zProf Γ z) (ppadEps Γ)) (fun _ => 0)
  obtain ⟨-, hok, hext, -, -⟩ := hT
  have hfeq : fvtx (R (Γ.enc, encRatVec z)) = fvtx ((Ext.extRows Γ (Ext.zProf Γ z) (ppadEps Γ)).map
      (fun r => (List.ofFn r.1, r.2)), List.ofFn (fun _ : Fin Γ.dim => (0 : ℚ))) := by
    rw [hRs Γ N z]
  have h2 : 2 ≤ (fvtx ((Ext.extRows Γ (Ext.zProf Γ z) (ppadEps Γ)).map
      (fun r => (List.ofFn r.1, r.2)), List.ofFn (fun _ : Fin Γ.dim => (0 : ℚ)))).1 := by
    obtain ⟨h0, h1, -⟩ := hok
    obtain ⟨x, hx⟩ := hne
    obtain ⟨w, hw⟩ := EPS.rat_feasible (Ext.extRows Γ (Ext.zProf Γ z) (ppadEps Γ)) ⟨x, hx⟩
    by_contra hlt
    push Not at hlt
    rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with hv | hv
    · exact h0 (by omega) w hw
    · obtain ⟨w', -, hw'⟩ := h1 hv 0
      simp at hw'
  refine ⟨_, hext hbd h2, ?_⟩
  have hpc : pairCode Γ.enc (encRatVec z) =
      Γ.enc.map (some ∘ Sum.inl) ++ none :: (encRatVec z).map (some ∘ Sum.inr) := rfl
  rw [hpc, hgs]
  show O (Γ.enc, (fvtx (R (Γ.enc, encRatVec z))).2) = _
  rw [hfeq, hOs]
