-- Prove2me | Theorems.hex_31.hex_3d.Thm_Formalism_MainNotions_ColumnSystems_Pf_tcx_capdiff
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tcx_capdiff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:13:55.279926+00:00
-- url     : https://prove2.me/theorems/313d99a4-66f4-5a89-9d49-f139555b9e7e
-- title:
--   Pf: tcx capdiff
-- statement:
--   The Pf construction uses the tcx capdiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCXNum.lean#L109-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCXNum.lean#L109-L123

import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_00.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCXNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.tcx_capdiff (p : ℕ) {s r : ℕ} (S : SegData s) (b b' : SegBlock s r) (l : ℕ) (D : ℤ) (hD : 0 ≤ D)
    (h : ∀ i : Fin s, ((coarseA p S b i : ℤ) - (oEff S b i : ℤ)) - ((coarseA p S b' i : ℤ) - (oEff S b' i : ℤ)) ≤ D) :
    cap p S b l - cap p S b' l ≤ (s : ℤ) * D := by sorry
