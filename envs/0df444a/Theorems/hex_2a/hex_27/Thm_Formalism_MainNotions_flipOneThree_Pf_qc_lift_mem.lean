-- Prove2me | Theorems.hex_2a.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_lift_mem
-- name    : Formalism.MainNotions.flipOneThree.Pf.qc_lift_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:58:49.327399+00:00
-- url     : https://prove2.me/theorems/2a2767eb-ffba-537e-b78e-513303aab2a4
-- title:
--   Pf: qc lift mem
-- statement:
--   The Pf construction uses the qc lift mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L196-L199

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

theorem Formalism.MainNotions.flipOneThree.Pf.qc_lift_mem (A : Type) [CommRing A] (r s : ℕ) (hs : s ≤ r) (hs' : s + 1 ≤ r + 1 + 1) (I : Fin s → Fin r) :
    initMinor A (qcLiftI I) hs' ∈ dualWeyl A (r + 1 + 1) (r + 1 + 1) (shapeC 1 (qcOm r s)) := by sorry
