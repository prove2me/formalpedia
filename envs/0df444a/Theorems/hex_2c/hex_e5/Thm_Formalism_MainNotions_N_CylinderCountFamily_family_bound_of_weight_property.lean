-- Prove2me | Theorems.hex_2c.hex_e5.Thm_Formalism_MainNotions_N_CylinderCountFamily_family_bound_of_weight_property
-- name    : Formalism.MainNotions.N.CylinderCountFamily.family_bound_of_weight_property
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:38.627867+00:00
-- url     : https://prove2.me/theorems/2ce5fc94-af21-59be-8fc3-286d75d11b06
-- title:
--   Cylinder Count Family: family bound of weight property
-- statement:
--   The Cylinder Count Family construction uses the family bound of weight property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L320-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L320-L322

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

theorem Formalism.MainNotions.N.CylinderCountFamily.family_bound_of_weight_property {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (J : ∀ x, Fm.Ix x → Type) (Dall Dgood : ∀ x i, J x i → ℕ)
    (A : ∀ x (i : Fm.Ix x) (ι : J x i), AllRowsAt (Fm.D x i) (Dall x i ι) (Dgood x i ι))
    (x₃ : ℝ) (hW : ∀ x ≥ x₃, ∀ i : Fm.Ix x, Formalism.MainNotions.N.LocalShareBounds.PropW (Fm.D x i)) : FamilyDeficitTheorem Fm J Dall Dgood A := by sorry
