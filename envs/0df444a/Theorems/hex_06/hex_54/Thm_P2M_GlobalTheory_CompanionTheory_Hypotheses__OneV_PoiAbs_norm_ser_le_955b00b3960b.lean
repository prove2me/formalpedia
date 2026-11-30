-- Prove2me | Theorems.hex_06.hex_54.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_norm_ser_le_955b00b3960b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_norm_ser_le_955b00b3960b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:32:30.502441+00:00
-- url     : https://prove2.me/theorems/0654dc05-ca46-5fa7-b3aa-ad378e46b2e4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs norm ser le 955b00b3960b: P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs norm ser le 955b00b3960b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs norm ser le 955b00b3960b construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs norm ser le 955b00b3960b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralEqTsumFd.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralEqTsumFd.lean#L146-L148

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.PoiAbs
variable {V C : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
  [T2Space V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [AddCommGroup C] [Countable C]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_norm_ser_le_955b00b3960b {a : C → ℂ} (ha : Summable fun t => ‖a t‖) {E : C → V → ℂ}
    (hEn : ∀ t b, ‖E t b‖ = 1) (b : V) : ‖ser a E b‖ ≤ ∑' t, ‖a t‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«PoiAbs».«norm_ser_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_norm_ser_le_955b00b3960b
