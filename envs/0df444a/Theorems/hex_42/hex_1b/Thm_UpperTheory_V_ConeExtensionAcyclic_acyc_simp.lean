-- Prove2me | Theorems.hex_42.hex_1b.Thm_UpperTheory_V_ConeExtensionAcyclic_acyc_simp
-- name    : UpperTheory.V.ConeExtensionAcyclic.acyc_simp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:29:06.301293+00:00
-- url     : https://prove2.me/theorems/421bfdbf-d33d-5f5a-a37f-80081d5cfca4
-- title:
--   Cone Extension Acyclic: acyc simp
-- statement:
--   The Cone Extension Acyclic construction uses the acyc simp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/AcycSimp.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/AcycSimp.lean#L9-L19

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_e6.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveConvex
import Definitions.hex_33.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_ExistsVert
import Definitions.hex_f1.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_ConeFinite
import Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_DualConvex
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.acyc_simp : ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → E →L[ℝ] ℝ} {T : Set E}, Good q T → FaceClosed (simp q T) ∧ simp q T 0 = univ ∧ Acyc (simp q T) := by sorry
