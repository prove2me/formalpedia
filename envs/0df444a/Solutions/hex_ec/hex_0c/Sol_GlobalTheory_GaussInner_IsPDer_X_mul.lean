-- Prove2me | solution 1 for GlobalTheory.GaussInner.IsPDer.X_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:19:52.393813+00:00
-- url     : https://prove2.me/submissions/d6c0c0e7-0b80-4d4c-9b0f-d5d35f676fa9

import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPowerSeries GlobalTheory.FockSeq
open GlobalTheory GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
theorem _root_.solution {k : σ} {E D : MvPowerSeries σ ℂ} (h : IsPDer k E D) (m : σ) :
    IsPDer k (X m * E) (X m * D + (if k = m then (1 : ℂ) else 0) • E)  := by
  have key : ∀ (F : MvPowerSeries σ ℂ) (β : σ →₀ ℕ), MvPowerSeries.coeff β (MvPowerSeries.X m * F) = if Finsupp.single m 1 ≤ β then MvPowerSeries.coeff (β - Finsupp.single m 1) F else 0 := by
    intro F β
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
    simp
  intro α
  have hk := h
  rw [key, map_add, map_smul, key]
  by_cases hm : Finsupp.single m 1 ≤ α
  · have hα : α = (α - Finsupp.single m 1) + Finsupp.single m 1 := (tsub_add_cancel_of_le hm).symm
    have hγ := h (α - Finsupp.single m 1)
    by_cases hkm : k = m
    · subst hkm
      have e1 : Finsupp.single k 1 ≤ α + Finsupp.single k 1 := le_add_self
      have e2 : α + Finsupp.single k 1 - Finsupp.single k 1 = α := by simp
      have e3 : ((α - Finsupp.single k 1 : σ →₀ ℕ) k : ℕ) + 1 = α k := by
        have := hm k
        simp at this ⊢
        omega
      have e4 : α - Finsupp.single k 1 + Finsupp.single k 1 = α := hα.symm
      rw [e4] at hγ
      rw [if_pos e1, e2, if_pos hm]
      simp only [smul_eq_mul, if_true, MvPowerSeries.coeff_smul]
      rw [← hγ]
      have e5 : ((α k : ℕ) : ℂ) = ((α - Finsupp.single k 1 : σ →₀ ℕ) k : ℕ) + 1 := by
        rw [← e3]; push_cast; ring
      rw [e5]
      ring
    · have e1 : ¬ Finsupp.single m 1 ≤ α + Finsupp.single k 1 → False := by
        intro hh; exact hh (le_trans hm le_self_add)
      have e1' : Finsupp.single m 1 ≤ α + Finsupp.single k 1 := le_trans hm le_self_add
      have e2 : α + Finsupp.single k 1 - Finsupp.single m 1 = (α - Finsupp.single m 1) + Finsupp.single k 1 := by
        ext i
        have := hm i
        simp [Finsupp.tsub_apply] at this ⊢
        omega
      rw [if_pos e1', e2, if_pos hm, if_neg hkm]
      simp only [zero_smul, add_zero]
      have e3 : ((α - Finsupp.single m 1 : σ →₀ ℕ) k : ℕ) = α k := by
        simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hkm]
      rw [← hγ, e3]
  · have hαm : α m = 0 := by
      have : ¬ (1 ≤ α m) := by simpa using hm
      omega
    by_cases hkm : k = m
    · subst hkm
      have e1' : Finsupp.single k 1 ≤ α + Finsupp.single k 1 := le_add_self
      have e2 : α + Finsupp.single k 1 - Finsupp.single k 1 = α := by simp
      rw [if_pos e1', e2, if_neg hm]
      simp [hαm]
    · have e1' : ¬ Finsupp.single m 1 ≤ α + Finsupp.single k 1 := by
        intro hh
        have := hh m
        simp [Finsupp.single_apply, Ne.symm hkm, hαm] at this
      rw [if_neg e1', if_neg hm, if_neg hkm]
      simp

