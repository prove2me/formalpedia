-- Prove2me | Theorems.hex_00.hex_65.Thm_Formalism_MainNotions_N_CylinderCountFamily_badAt_leC
-- name    : Formalism.MainNotions.N.CylinderCountFamily.badAt_leC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:38.721744+00:00
-- url     : https://prove2.me/theorems/00658612-c7dd-5bdf-8478-b02c07287771
-- title:
--   Cylinder Count Family: bad At le C
-- statement:
--   The Cylinder Count Family construction uses the bad At le C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JCount.lean#L21-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JCount.lean#L21-L159

import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_e3.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCount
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
variable (D : D7) {Dall Dgood : ℕ}

theorem Formalism.MainNotions.N.CylinderCountFamily.badAt_leC (D : D7) {Dall Dgood : ℕ} (A : AllRowsAt D Dall Dgood) (n₀ : ℕ) (Alev C₃ c₃ cb CL : ℝ) (hc : 0 < c₃)
    (h : CylinderCountUniformAt D A n₀ Alev C₃ c₃ cb CL) :
    ∃ (S0 : Finset (Tup D 0)) (S1 : Finset (Tup D 1)), (∀ t ∈ S0, ¬ goodAt D 0 t) ∧ (∀ t ∈ S1, ¬ goodAt D 1 t) ∧
      (Dall : ℝ) - (Dgood : ℝ) ≤ kF c₃ * (locShare D A.eVec 0 S0 + locShare D A.eVec 1 S1) * (Dall : ℝ) := by sorry
