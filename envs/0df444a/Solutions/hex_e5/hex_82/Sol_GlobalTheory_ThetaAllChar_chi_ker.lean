-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.chi_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:29:58.139072+00:00
-- url     : https://prove2.me/submissions/c0a55f1f-3341-4b38-bdf8-63971a4b48bf

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_33.hex_dd.Thm_GlobalTheory_OrientedFormLaws_hO_mul_left
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_OrientedFormLaws_symplOH_laws
import Theorems.hex_98.hex_a0.Thm_GlobalTheory_RatAnnih_ratL_annihilator
import Theorems.hex_5a.hex_a5.Thm_GlobalTheory_ThetaAllChar_chi_rat
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_ThetaAllChar_exists_std
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ThetaAllChar_smul_mem_ratL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsCharAF D.host.F ψ) (x : WO S T) :
    (∀ γ : ratL T S, chi ψ S T γ x = 1) ↔ x ∈ ratL T S := by
  constructor
  · intro h
    obtain ⟨ψ₀, hstd, a, ha, hψa⟩ := exists_std hψ
    have hlaws := GlobalTheory.OrientedFormLaws.symplOH_laws D S T
    set c : AF D.host.F := algebraMap D.host.F (AF D.host.F) a with hc
    have hmap : (c • x : WO S T) = x.map fun z => algebraMap (AF D.host.F) (AE D) c * z := by
      ext i j
      simp [Matrix.smul_apply, Algebra.smul_def]

    have key : ∀ y : WO S T, symplO S T (c • x) y = c * symplO S T x y := by
      intro y
      rw [hmap]
      unfold symplO
      rw [GlobalTheory.OrientedFormLaws.hO_mul_left, mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    have hx' : (c • x : WO S T) ∈ ratL T S := by
      refine (GlobalTheory.RatAnnih.ratL_annihilator D ψ₀ hstd S T _).1 ?_
      intro γ hγ
      rw [key, hc, ← hψa, ← hlaws.2.2.2.1]
      exact h ⟨γ, hγ⟩
    have hback := smul_mem_ratL a⁻¹ hx'
    rw [hc, smul_smul, ← map_mul, inv_mul_cancel₀ ha, map_one, one_smul] at hback
    exact hback
  · intro hx γ
    exact chi_rat hψ γ.2 hx
