-- Prove2me | solution 1 for GlobalTheory.VacMoveLow.halfInd_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:15.957824+00:00
-- url     : https://prove2.me/submissions/5cdf9a17-8983-41ce-9115-c8c6e3a24f7c

import Mathlib
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdPartialEqZero
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
import Definitions.hex_39.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatOIffOfSt
import Definitions.hex_75.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnArrowRealAverageHoweDualityFockComponent
import Theorems.hex_48.hex_ce.Thm_GlobalTheory_SplitLinear_actO_mul
import Theorems.hex_81.hex_ee.Thm_GlobalTheory_VacMoveLow_actO_one_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)
end GlobalTheory.FunObj
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.VacMoveLow
variable {D : D7}
theorem solution {S T : HSp D} {e : AE D} (Λ : AddSubgroup (WO S T)) {h he ho : GA D T} (hs : h = he * ho)
    (hfix : ∀ w, IsHalf e w → actO S T 1 ho w = w) (hfix' : ∀ w, IsHalf e w → actO S T 1 ho⁻¹ w = w) (x : WO S T) :
    halfInd e Λ (actO S T 1⁻¹ he⁻¹ x) = halfInd e Λ (actO S T 1⁻¹ h⁻¹ x) := by
  apply halfInd_congr
  have e0 : actO S T 1⁻¹ (ho⁻¹ * he⁻¹) x = actO S T 1 ho⁻¹ (actO S T 1⁻¹ he⁻¹ x) := by
    rw [← GlobalTheory.SplitLinear.actO_mul, one_mul]
  rw [hs, mul_inv_rev, e0]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hfix' _ h2]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have e2 := hfix _ h2
    rw [← GlobalTheory.SplitLinear.actO_mul, mul_one, mul_inv_cancel, actO_one_one] at e2
    rw [← e2] at h1 h2
    exact ⟨h1, h2⟩
