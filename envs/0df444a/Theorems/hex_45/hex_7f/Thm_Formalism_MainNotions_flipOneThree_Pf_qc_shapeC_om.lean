-- Prove2me | Theorems.hex_45.hex_7f.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_shapeC_om
-- name    : Formalism.MainNotions.flipOneThree.Pf.qc_shapeC_om
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:03:12.805442+00:00
-- url     : https://prove2.me/theorems/457fb6f6-9569-56dd-a6c3-61f739d89b94
-- title:
--   Pf: qc shape C om
-- statement:
--   The Pf construction uses the qc shape C om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L178-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L178-L194

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.qc_shapeC_om (r s : ℕ) (hs : s ≤ r) : shapeC 1 (qcOm r s) = qcOm (r + 1 + 1) (s + 1) := by sorry
