-- Prove2me | Theorems.hex_00.hex_e7.Thm_P2M_Formalism_MainNotions_BridgeLemma__weak_numerical_bound_038ac0be725b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__weak_numerical_bound_038ac0be725b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:09.852768+00:00
-- url     : https://prove2.me/theorems/00e78de6-e5d1-5efb-a95c-c5cba200e818
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  weak numerical bound 038ac0be725b: P2 M Formalism Main Notions Bridge Lemma  weak numerical bound 038ac0be725b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  weak numerical bound 038ac0be725b construction uses the P2 M Formalism Main Notions Bridge Lemma  weak numerical bound 038ac0be725b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L14-L42

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__weak_numerical_bound_038ac0be725b (r f : ℕ) (NT G HH w0 cf lf C : ℝ) (hNT : 1 ≤ NT) (hNT2 : NT ^ 2 ≤ HH) (hG1 : 1 ≤ G)
    (hG : G ≤ HH) (hw0 : 0 ≤ w0) (hw : w0 * 9 ^ f ≤ HH) (hcf : 0 ≤ cf)
    (hE : 23 + cf + 3 * lf + 11 * r + 16 * (r : ℝ) ^ 2 ≤ C * (r : ℝ) ^ 2) :
    NT * G ^ cf * G * (w0 * HH ^ (11 + 3 * lf)) * positionCount r f 1 NT G HH ≤ HH ^ (C * (r : ℝ) ^ 2) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«weak_numerical_bound» := P2M_Formalism_MainNotions_BridgeLemma__weak_numerical_bound_038ac0be725b
