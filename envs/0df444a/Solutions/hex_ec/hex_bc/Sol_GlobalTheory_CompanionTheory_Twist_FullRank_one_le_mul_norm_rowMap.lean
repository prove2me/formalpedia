-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Twist.FullRank.one_le_mul_norm_rowMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:49.189712+00:00
-- url     : https://prove2.me/submissions/fbc3fbdb-3762-4449-bc29-95c5cd460c54

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
import Theorems.hex_ed.hex_01.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_norm_det_le_factorial_mul_prod
import Theorems.hex_0d.hex_b2.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_exists_exchange
import Theorems.hex_40.hex_21.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_det_mem_of_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}
namespace GlobalTheory.CompanionTheory.Twist.FullRank
theorem _root_.solution (R : Subring E) [Nonempty ι] (ε : ι → E →+* ℂ)
    (hprod : ∀ z ∈ R, z ≠ 0 → 1 ≤ ∏ i, ‖ε i z‖) {d n₀ : ℕ}
    (A : ι → Matrix (Fin a) (Fin a) ℂ) (hA : ∀ i, ‖(A i).det‖ = 1) {T : ℝ} (hT : 0 ≤ T)
    (γ : Matrix (Fin d) (Fin a) E) (hγ : γ.rank = a) (hint : ∀ i j, (n₀ : E) * γ i j ∈ R)
    (hy : ∀ k, ‖rowMap ε A (γ k)‖ ≤ T) (v : Fin a → E) (hv : v ≠ 0)
    (hvint : ∀ j, (n₀ : E) * v j ∈ R) (hn₀ : 0 < n₀) :
    1 ≤ (n₀ : ℝ) ^ a * a.factorial * T ^ (a - 1) * ‖rowMap ε A v‖ := by
  classical
  obtain ⟨s, k, hdet⟩ := exists_exchange γ hγ v hv
  set B := (γ.submatrix s id).updateRow k v with hB
  have hn0E : (n₀ : E) ≠ 0 := by
    have : ((n₀ : ℂ)) ≠ 0 := by exact_mod_cast hn₀.ne'
    intro h
    apply this
    have h2 := congrArg (ε (Classical.arbitrary ι)) h
    simpa using h2
  set m := ‖rowMap ε A v‖ with hm
  set L : ℝ := (n₀ : ℝ) ^ a * a.factorial * T ^ (a - 1) * m with hL
  have hL0 : 0 ≤ L := by positivity
  set z : E := ((n₀ : E) • B).det with hz
  have hzR : z ∈ R := by
    refine det_mem_of_entries R _ fun r c => ?_
    by_cases h : r = k
    · subst h; simpa [hB, updateRow_self] using hvint c
    · simpa [hB, updateRow_ne h] using hint (s r) c
  have hz' : z = (n₀ : E) ^ a * B.det := by
    simp [hz, det_smul]
  have hz0 : z ≠ 0 := by
    rw [hz']; exact mul_ne_zero (pow_ne_zero _ hn0E) hdet
  have hbound : ∀ i, ‖ε i z‖ ≤ L := by
    intro i
    have h1 : ε i B.det = (B.map (ε i)).det := by
      simpa using RingHom.map_det (ε i) B
    have h2 : ‖(B.map (ε i)).det‖ = ‖(B.map (ε i) * A i).det‖ := by
      rw [det_mul, norm_mul, hA i, mul_one]
    have h3 : ‖(B.map (ε i) * A i).det‖ ≤
        a.factorial * ∏ r, (Function.update (fun _ => T) k m) r := by
      refine norm_det_le_factorial_mul_prod _ _ fun r c => ?_
      have hrow : (B.map (ε i) * A i) r c = rowMap ε A (B r) i c := rfl
      rw [hrow]
      by_cases h : r = k
      · subst h
        simp only [hB, updateRow_self, Function.update_self]
        exact (norm_le_pi_norm _ c).trans (norm_le_pi_norm (rowMap ε A v) i)
      · simp only [hB, updateRow_ne h, Function.update_of_ne h]
        exact ((norm_le_pi_norm _ c).trans (norm_le_pi_norm (rowMap ε A _) i)).trans (hy (s r))
    have h4 : ∏ r, (Function.update (fun _ => T) k m) r = m * T ^ (a - 1) := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ k)]
      simp [Finset.card_sdiff]
    rw [h4] at h3
    rw [hz', map_mul, map_pow, norm_mul, norm_pow, h1, h2]
    have h5 : ‖ε i (n₀ : E)‖ = n₀ := by simp
    rw [h5, hL]
    calc (n₀ : ℝ) ^ a * ‖(B.map (ε i) * A i).det‖
        ≤ (n₀ : ℝ) ^ a * (a.factorial * (m * T ^ (a - 1))) := by gcongr
      _ = _ := by ring
  have h6 : 1 ≤ L ^ Fintype.card ι := by
    calc (1 : ℝ) ≤ ∏ i, ‖ε i z‖ := hprod z hzR hz0
      _ ≤ ∏ _i : ι, L := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hbound i
      _ = L ^ Fintype.card ι := by simp [Finset.card_univ]
  by_contra hlt
  push_neg at hlt
  exact absurd h6 (not_le.2 (pow_lt_one₀ hL0 hlt Fintype.card_ne_zero))
end GlobalTheory.CompanionTheory.Twist.FullRank
