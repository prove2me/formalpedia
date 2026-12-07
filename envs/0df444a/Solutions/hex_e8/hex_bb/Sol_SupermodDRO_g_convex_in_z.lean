-- Prove2me | solution 1 for SupermodDRO.g_convex_in_z
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:29:52.390105+00:00
-- url     : https://prove2.me/submissions/2946dbf7-9d58-4f58-b93d-8a689b2af8f4

import Mathlib
import Definitions.hex_32.hex_81.Def_SupermodDRO_secondStageCost

open Matrix

theorem solution {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ) (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ) (b : Fin m → ℝ) (x : Fin l → ℝ) :
    Convex ℝ {p : (Fin n → ℝ) × ℝ |
      SupermodDRO.secondStageCost W U V v0 b x p.1 ≤ (p.2 : EReal)} := by
  -- from `g(z) ≤ t` and `t < s`, a feasible `y` with `b ⬝ᵥ y < s`
  have pick : ∀ (z : Fin n → ℝ) (t s : ℝ),
      SupermodDRO.secondStageCost W U V v0 b x z ≤ (t : EReal) → t < s →
      ∃ y, V *ᵥ z + v0 ≤ W *ᵥ x + U *ᵥ y ∧ b ⬝ᵥ y < s := by
    intro z t s hz hts
    have hlt : SupermodDRO.secondStageCost W U V v0 b x z < (s : EReal) :=
      lt_of_le_of_lt hz (EReal.coe_lt_coe_iff.mpr hts)
    unfold SupermodDRO.secondStageCost at hlt
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hyf, hy2⟩ := iInf_lt_iff.mp hy
    exact ⟨y, hyf, EReal.coe_lt_coe_iff.mp hy2⟩
  rintro ⟨z1, t1⟩ h1 ⟨z2, t2⟩ h2 a c ha hc hac
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 ⊢
  obtain rfl : c = 1 - a := by linarith
  rw [← EReal.le_of_forall_lt_iff_le]
  intro s hs
  have hs' : a * t1 + (1 - a) * t2 < s := EReal.coe_lt_coe_iff.mp hs
  set ε := s - (a * t1 + (1 - a) * t2) with hε
  have hεpos : 0 < ε := by linarith
  obtain ⟨y1, hy1, hb1⟩ := pick z1 t1 (t1 + ε) h1 (by linarith)
  obtain ⟨y2, hy2, hb2⟩ := pick z2 t2 (t2 + ε) h2 (by linarith)
  unfold SupermodDRO.secondStageCost
  refine iInf₂_le_of_le (a • y1 + (1 - a) • y2) ?_ ?_
  · intro i
    have e1 := hy1 i
    have e2 := hy2 i
    simp only [Pi.add_apply, mulVec_add, mulVec_smul, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linarith [mul_le_mul_of_nonneg_left e1 ha, mul_le_mul_of_nonneg_left e2 hc]
  · rw [EReal.coe_le_coe_iff, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hb1.le ha, mul_le_mul_of_nonneg_left hb2.le hc]
