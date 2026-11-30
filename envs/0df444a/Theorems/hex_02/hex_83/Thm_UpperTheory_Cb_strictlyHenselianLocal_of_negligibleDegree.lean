-- Prove2me | Theorems.hex_02.hex_83.Thm_UpperTheory_Cb_strictlyHenselianLocal_of_negligibleDegree
-- name    : UpperTheory.Cb.strictlyHenselianLocal_of_negligibleDegree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:55:56.829368+00:00
-- url     : https://prove2.me/theorems/0283f253-127f-4276-9d96-507321272b90
-- title:
--   Cb: strictly Henselian Local of negligible Degree
-- statement:
--   The Cb construction uses the strictly Henselian Local of negligible Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/StrictlyHenselianLocalOfNegligibleDegree.lean#L77-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/StrictlyHenselianLocalOfNegligibleDegree.lean#L77-L108

import Mathlib
import Definitions.hex_fe.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSys
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_e9.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_StrictlyHenselianLocalOfNegligibleDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory.E.E4 LateralTheory.E.StrictHenselianNeighbourhood

theorem UpperTheory.Cb.strictlyHenselianLocal_of_negligibleDegree :
    LateralTheory.E.LeafDegCut.LeafNeg → LateralTheory.E.StrictHenselianNeighbourhood.LeafSHHens := by sorry
