-- Prove2me | Theorems.hex_42.hex_07.Thm_P2M_GlobalTheory_ConvRDeriv_oneP_add__e633a872b97e
-- name    : P2M_GlobalTheory_ConvRDeriv_oneP_add__e633a872b97e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:20.132896+00:00
-- url     : https://prove2.me/theorems/4207ffc4-1741-5c74-9727-5face6c5ef02
-- title:
--   P2 M Global Theory Conv RDeriv one P add  e633a872b97e: P2 M Global Theory Conv RDeriv one P add  e633a872b97e
-- statement:
--   The P2 M Global Theory Conv RDeriv one P add  e633a872b97e construction uses the P2 M Global Theory Conv RDeriv one P add  e633a872b97e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RightDerivativeRightConvolutionEqTestFunction.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RightDerivativeRightConvolutionEqTestFunction.lean#L26-L32

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_ae.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightDerivativeRightConvolutionEqTestFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open scoped Topology ContDiff TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConvRDeriv
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}

theorem P2M_GlobalTheory_ConvRDeriv_oneP_add__e633a872b97e (hθ : IsInfFam θ) (hX : X ∈ lieAt V τ) (s t : ℝ) :
    oneP θ V τ X (s + t) = oneP θ V τ X s * oneP θ V τ X t := by sorry

alias «GlobalTheory».«ConvRDeriv».«oneP_add'» := P2M_GlobalTheory_ConvRDeriv_oneP_add__e633a872b97e
