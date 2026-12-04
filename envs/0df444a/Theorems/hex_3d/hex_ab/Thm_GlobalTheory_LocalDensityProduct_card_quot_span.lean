-- Prove2me | Theorems.hex_3d.hex_ab.Thm_GlobalTheory_LocalDensityProduct_card_quot_span
-- name    : GlobalTheory.LocalDensityProduct.card_quot_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:59.455343+00:00
-- url     : https://prove2.me/theorems/3dab7bfd-d8bf-5782-a156-4249308c9a75
-- title:
--   Local Density Product: card quot span
-- statement:
--   The Local Density Product construction uses the card quot span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ProductLocalDensitiesAdeleCharacter.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ProductLocalDensitiesAdeleCharacter.lean#L29-L47

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndexStatement
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscrStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEqStandardAdeleCharRationalDilateStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInvStatement
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityProduct
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.LocalDensityProduct.card_quot_span (v : HeightOneSpectrum (𝓞 F)) (c : v.adicCompletionIntegers F)
    (hc : (c : Fv F v) ≠ 0) :
    (Nat.card (v.adicCompletionIntegers F ⧸ Ideal.span {c}) : ℝ) = ‖(c : Fv F v)‖⁻¹ := by sorry
