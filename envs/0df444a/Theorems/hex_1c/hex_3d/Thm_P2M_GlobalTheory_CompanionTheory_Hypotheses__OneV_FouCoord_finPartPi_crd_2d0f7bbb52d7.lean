-- Prove2me | Theorems.hex_1c.hex_3d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_finPartPi_crd_2d0f7bbb52d7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_finPartPi_crd_2d0f7bbb52d7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:56:43.685687+00:00
-- url     : https://prove2.me/theorems/1c3dec4d-46ee-5582-914c-0342d8c540a3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fin Part Pi crd 2d0f7bbb52d7: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fin Part Pi crd 2d0f7bbb52d7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fin Part Pi crd 2d0f7bbb52d7 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fin Part Pi crd 2d0f7bbb52d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L250-L255

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_finPartPi_crd_2d0f7bbb52d7 {d : ℕ} (b : Module.Basis (Fin d) F E) {M : ℕ}
    (X : Fin 1 → Fin M → AF F ⊗[F] E) :
    finPartPi (crd (AF F) b M X) = crd (Af F) b M (projFin X) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«finPartPi_crd» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_finPartPi_crd_2d0f7bbb52d7
