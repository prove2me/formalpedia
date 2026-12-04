-- Prove2me | solution 1 for GlobalTheory.MirTower.secondCountable_GA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:04.486495+00:00
-- url     : https://prove2.me/submissions/9a373dd1-15ea-480c-83dd-e2026d627cb8

import Mathlib
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLast
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotientStatement
import Definitions.hex_b7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotientStatement
import Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralMulConjEqOfLintegral
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.MirTower
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
namespace GlobalTheory.MirTower
theorem _root_.solution : SecondCountableTopology (GA E a) := by
  haveI : SecondCountableTopology (Matrix (Fin a) (Fin a) (Ad E)) :=
    inferInstanceAs (SecondCountableTopology (Fin a → Fin a → Ad E))
  haveI : SecondCountableTopology (Matrix (Fin a) (Fin a) (Ad E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
end GlobalTheory.MirTower
