-- Prove2me | Theorems.hex_1f.hex_30.Thm_GlobalTheory_CompanionTheory_RswNoFrame_det_hsum_ne_zero
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.det_hsum_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:32:52.663671+00:00
-- url     : https://prove2.me/theorems/1f30445e-f35e-5f8c-8782-e54b32b9dc2a
-- title:
--   Rsw No Frame: det hsum ne zero
-- statement:
--   The Rsw No Frame construction uses the det hsum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L158-L163

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {E : Type*} [Field E]

theorem GlobalTheory.CompanionTheory.RswNoFrame.det_hsum_ne_zero {r t : ℕ} {b : Matrix (Fin r) (Fin r) E} (hb : b.det ≠ 0) : (hsum t b).det ≠ 0 := by sorry
