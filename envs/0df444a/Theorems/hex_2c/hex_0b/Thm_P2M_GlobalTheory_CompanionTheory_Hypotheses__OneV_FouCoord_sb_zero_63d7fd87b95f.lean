-- Prove2me | Theorems.hex_2c.hex_0b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_sb_zero_63d7fd87b95f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_sb_zero_63d7fd87b95f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:49.053859+00:00
-- url     : https://prove2.me/theorems/2c0bde76-15b8-502f-8bf3-75f791f1dc6f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord sb zero 63d7fd87b95f: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord sb zero 63d7fd87b95f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord sb zero 63d7fd87b95f construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord sb zero 63d7fd87b95f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L283-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L283-L284

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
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
variable {M n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_sb_zero_63d7fd87b95f : IsSchwartzBruhat (0 : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«sb_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_sb_zero_63d7fd87b95f
