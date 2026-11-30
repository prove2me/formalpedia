-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:13:49.973152+00:00
-- url     : https://prove2.me/submissions/e027b0c3-7395-4b18-adb3-a0b747ddd605

import Mathlib
import Definitions.hex_69.hex_30.Def_HypergraphUnreliability_FPRAS_CommonAlgorithm
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain
import Theorems.hex_4d.hex_2e.Thm_HypergraphUnreliability_FPRAS_lemma_7_3_one_sample
import Theorems.hex_e7.hex_d2.Thm_HypergraphUnreliability_FPRAS_logLower_bounds
import Theorems.hex_87.hex_25.Thm_HypergraphUnreliability_FPRAS_lemma_7_3_one_draw

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.L73C

open HypergraphUnreliability.FPRAS LabeledHypergraph

lemma eqvGen_empty {α : Type} {r : α → α → Prop} (hr : ∀ u v, ¬ r u v) {u v : α}
    (h : Relation.EqvGen r u v) : u = v := by
  induction h with
  | rel a b hab => exact absurd hab (hr a b)
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma m_pos (x : CommonInstance) (hs : x.IsSamplingCase) : 1 ≤ x.m := by
  by_contra hm
  have hm0 : x.m = 0 := by omega
  have hn := hs.1.two_le
  have hc := hs.1.connected ⟨0, by omega⟩ ⟨1, by omega⟩
  have := eqvGen_empty (r := fun u v => ∃ e, e ∉ (∅ : Finset (Fin x.m)) ∧ u ∈ x.H.inc e ∧ v ∈ x.H.inc e)
    (fun u v ⟨e, _⟩ => by have := e.2; omega) hc
  simp [Fin.ext_iff] at this

theorem common_bound (x : CommonInstance) (hx : x.Valid) (hs : x.IsSamplingCase) :
    tvDist x.params.sampleLaw x.params.exactSampleLaw ≤ ((x.ε.val / (128 * x.N) : ℚ) : ℝ) := by
  set P := x.params with hP
  have hH : P.H.Standing := hs.1
  have hr : ∀ e, 0 < P.r e := fun e => by simp [hP, CommonInstance.params]
  have hΛ : P.Λ = P.H.minCut P.r := by
    have := map_minCut (Nat.castAddMonoidHom ℚ) Nat.mono_cast x.H (fun _ => (1 : ℕ))
    simp only [hP, CommonInstance.params, minCutCount]
    simpa using this
  have hm := m_pos x hs
  have hn := hs.1.two_le
  have hNnat : 1 ≤ x.graph.n.choose 2 := Nat.choose_pos hn
  have hN : (1 : ℚ) ≤ x.N := by unfold CommonInstance.N; exact_mod_cast hNnat
  have hεpos : 0 < x.ε.val := by
    unfold Frac.val; exact div_pos (by exact_mod_cast hx.ε_pos) (by exact_mod_cast hx.ε_den)
  have hεlt : x.ε.val < 1 := by
    unfold Frac.val
    rw [div_lt_one (by exact_mod_cast hx.ε_den)]; exact_mod_cast hx.ε_lt
  have hmq : (1 : ℚ) ≤ x.m := by exact_mod_cast hm
  have hηpos : 0 < x.η := by unfold CommonInstance.η; positivity
  obtain ⟨hT0, hT1, hT2, -⟩ := logLower_bounds x.p.num x.p.den x.η hs.2.1 hs.2.2 hηpos
  have hT'0 : 0 ≤ x.T' := by exact_mod_cast hT0
  have hT'H : x.T' ≤ x.H₀ := by
    have : ((x.T' : ℚ) : ℝ) < ((x.H₀ : ℕ) : ℝ) := lt_of_le_of_lt hT1 hT2
    exact_mod_cast this.le
  have hH0 : (1 : ℚ) ≤ x.H₀ := by unfold CommonInstance.H₀; exact_mod_cast Nat.succ_pos _
  -- L ≥ m H₀
  have hLge : (x.m : ℚ) * x.H₀ ≤ x.L := by
    have h1 : 128 * x.N * (x.m : ℚ) ^ 2 * (x.H₀ : ℚ) ^ 2 / x.ε.val ≤ x.L := Nat.le_ceil _
    have h2 : (x.m : ℚ) * x.H₀ ≤ 128 * x.N * (x.m : ℚ) ^ 2 * (x.H₀ : ℚ) ^ 2 / x.ε.val := by
      rw [le_div_iff₀ hεpos]
      have : (x.m : ℚ) * x.H₀ * x.ε.val ≤ (x.m : ℚ) * x.H₀ * 1 := by
        apply mul_le_mul_of_nonneg_left hεlt.le; positivity
      nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0:ℚ) ≤ 127 * (x.m : ℚ) * x.H₀),
        mul_le_mul_of_nonneg_left hmq (by positivity : (0:ℚ) ≤ (x.m : ℚ) * x.H₀),
        mul_le_mul_of_nonneg_left hH0 (by positivity : (0:ℚ) ≤ (x.m : ℚ) ^ 2 * x.H₀)]
    exact h2.trans h1
  have hLpos : (0 : ℚ) < x.L := lt_of_lt_of_le (by positivity) hLge
  have hh : 0 ≤ P.h := by simp only [hP, CommonInstance.params]; positivity
  have hsum : P.h * ∑ e, P.r e ≤ 1 := by
    simp only [hP, CommonInstance.params, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [div_mul_eq_mul_div, div_le_one hLpos]
    calc x.T' * x.m ≤ x.H₀ * x.m := mul_le_mul_of_nonneg_right hT'H (by positivity)
      _ = x.m * x.H₀ := by ring
      _ ≤ x.L := hLge
  -- the bit width
  set v : ℚ := 128 * x.N * (x.N + x.L * (2 * x.m + 2)) / x.ε.val with hv
  have hvpos : 0 < v := by rw [hv]; positivity
  have hne : {q : ℕ | 1 ≤ q ∧ v ≤ 2 ^ q}.Nonempty := by
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt v (by norm_num : (1 : ℚ) < 2)
    refine ⟨q + 1, by omega, ?_⟩
    have : (2 : ℚ) ^ q ≤ 2 ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hqmem : P.q ∈ {q : ℕ | 1 ≤ q ∧ v ≤ 2 ^ q} := by
    simp only [hP, CommonInstance.params, bitWidth]
    exact Nat.sInf_mem hne
  have hq1 : 1 ≤ P.q := hqmem.1
  have hq2 : v ≤ 2 ^ P.q := hqmem.2
  have h2 := lemma_7_3_one_sample P hH hr hΛ hh hsum hq1
  refine h2.trans ?_
  -- arithmetic
  have hPL : P.L = x.L := rfl
  rw [hPL]
  have hNr : ((x.graph.n.choose 2 : ℕ) : ℝ) = ((x.N : ℚ) : ℝ) := by
    unfold CommonInstance.N; push_cast; rfl
  rw [hNr]
  have hvr : ((v : ℚ) : ℝ) ≤ (2 : ℝ) ^ P.q := by exact_mod_cast hq2
  have hvr' : (0 : ℝ) < ((v : ℚ) : ℝ) := by exact_mod_cast hvpos
  have hK : ((x.N : ℚ) : ℝ) + (x.L : ℝ) * (2 * (x.m : ℝ) + 2) = (((x.N + x.L * (2 * x.m + 2)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [hK, one_div_pow, mul_one_div]
  rw [div_le_iff₀ (by positivity)]
  have hfin : (((x.N + x.L * (2 * x.m + 2)) : ℚ) : ℝ) = ((x.ε.val / (128 * x.N) : ℚ) : ℝ) * ((v : ℚ) : ℝ) := by
    rw [← Rat.cast_mul]
    congr 1
    rw [hv]; field_simp
  rw [hfin]
  apply mul_le_mul_of_nonneg_left hvr
  have : (0 : ℚ) ≤ x.ε.val / (128 * x.N) := by positivity
  exact_mod_cast this

end HypergraphUnreliability.FPRAS.L73C

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.L73C LabeledHypergraph in
theorem solution :
    (∀ {α : Type} [Fintype α] (cats : List (ℚ × α)) (d : α) (q C : ℕ),
      (∀ c ∈ cats, 0 ≤ c.1) → (cats.map Prod.fst).sum = 1 → cats.length ≤ C →
      tvDist (fixedBitLaw cats d q) (fun y => ((categoryMass cats y : ℚ) : ℝ)) ≤
        (C : ℝ) * (1 / 2 : ℝ) ^ q) ∧
    (∀ {n m : ℕ} (P : SamplerParams n m), P.H.Standing → (∀ e, 0 < P.r e) →
      P.Λ = P.H.minCut P.r → 0 ≤ P.h → P.h * ∑ e, P.r e ≤ 1 → 1 ≤ P.q →
      tvDist P.sampleLaw P.exactSampleLaw ≤
        (((n.choose 2 : ℕ) : ℝ) + (P.L : ℝ) * (2 * (m : ℝ) + 2)) * (1 / 2 : ℝ) ^ P.q) ∧
    (∀ x : CommonInstance, x.Valid → x.IsSamplingCase →
      tvDist x.params.sampleLaw x.params.exactSampleLaw ≤ ((x.ε.val / (128 * x.N) : ℚ) : ℝ)) :=
  ⟨fun cats d q C h1 h2 h3 => lemma_7_3_one_draw cats d q C h1 h2 h3,
   fun P a b c d e f => lemma_7_3_one_sample P a b c d e f,
   fun x hx hs => common_bound x hx hs⟩
