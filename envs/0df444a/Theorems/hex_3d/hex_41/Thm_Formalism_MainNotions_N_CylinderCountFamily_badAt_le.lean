-- Prove2me | Theorems.hex_3d.hex_41.Thm_Formalism_MainNotions_N_CylinderCountFamily_badAt_le
-- name    : Formalism.MainNotions.N.CylinderCountFamily.badAt_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:37.139419+00:00
-- url     : https://prove2.me/theorems/3d417c70-fe9d-5008-b630-086428dbf168
-- title:
--   Cylinder Count Family: bad At le
-- statement:
--   The Cylinder Count Family construction uses the bad At le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L102-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L102-L248

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial

theorem Formalism.MainNotions.N.CylinderCountFamily.badAt_le (D : D7) {Dall Dgood : ℕ} (A : AllRowsAt D Dall Dgood) (n₀ : ℕ) (Alev C₃ c₃ cb CL : ℝ) (hc : 0 < c₃)
    (h : Adm2At D A n₀ Alev C₃ c₃ cb CL) :
    ∃ (S0 : Finset (Tup D 0)) (S1 : Finset (Tup D 1)), (∀ t ∈ S0, ¬ goodAt D 0 t) ∧ (∀ t ∈ S1, ¬ goodAt D 1 t) ∧
      (Dall : ℝ) - (Dgood : ℝ) ≤ kF c₃ * (locShare D A.eVec 0 S0 + locShare D A.eVec 1 S1) * (Dall : ℝ) := by sorry
