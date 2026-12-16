-- Prove2me | Theorems.hex_18.hex_a4.Thm_GlobalTheory_PDForm_Poincare_eq_zero_of_algebraMap_mem_rel
-- name    : GlobalTheory.PDForm.Poincare.eq_zero_of_algebraMap_mem_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:30:51.750082+00:00
-- url     : https://prove2.me/theorems/18a4427e-214a-587f-a7ed-342759a82fbb
-- title:
--   Poincare: eq zero of algebra Map mem rel
-- statement:
--   The Poincare construction uses the eq zero of algebra Map mem rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareLemmaTruncatedDivPowerPolyOneVariable.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareLemmaTruncatedDivPowerPolyOneVariable.lean#L20-L28

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilProperties
import Definitions.hex_a7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAndAugmentationMap
import Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerLinEMulE
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfIsStd
import Definitions.hex_e4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerPolyAlgebraHomotopyIdentityStatement
import Definitions.hex_ee.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationHomotopyOperatorFiltrationPropertiesStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamAlgebraQuotientRingSurjectiveAndKernelStatement
import Definitions.hex_ae.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientDividedPowerFiltrationCompatibleFormsStatement
import Definitions.hex_cc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLemmaTruncatedDivPowerPolyOneVariable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.Poincare

theorem GlobalTheory.PDForm.Poincare.eq_zero_of_algebraMap_mem_rel {R G : Type} [CommRing R] [CommRing G] [Algebra R G] {J' : Ideal G}
    (δ' : DividedPowers J') (g : G) (hg : algebraMap G (DR R G) g ∈ rel R δ') : g = 0 := by sorry
