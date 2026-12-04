-- Prove2me | Theorems.hex_48.hex_b9.Thm_GlobalTheory_CompanionTheory_KerUniq_main
-- name    : GlobalTheory.CompanionTheory.KerUniq.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:34:21.247243+00:00
-- url     : https://prove2.me/theorems/48b93330-5b24-576e-882b-3894a62b8de0
-- title:
--   Ker Uniq: main
-- statement:
--   The Ker Uniq construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelUniqueness.lean#L241-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelUniqueness.lean#L241-L292

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_c7.hex_69.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ContinuousIteratedFDerivPartial
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerUniq
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] msK
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_27
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_28
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_29
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_31
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_33
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_36
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_37
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_117
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_118
variable {E : KMod n} {β : Mat n → ℝ} {v : E.V} {k : Mat n → (E.V →L[ℂ] E.V)}

theorem GlobalTheory.CompanionTheory.KerUniq.main : PositivityTheory.RgBcC.KerUniq := by sorry
