-- Prove2me | Theorems.hex_39.hex_87.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_pow
-- name    : Formalism.MainNotions.Gaps.MI.isUnitri_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:52:54.902191+00:00
-- url     : https://prove2.me/theorems/39871dbd-f461-4bc9-b36c-24def804006f
-- title:
--   MI: is Unitri pow
-- statement:
--   The MI construction uses the is Unitri pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralIdx.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralIdx.lean#L63-L67

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}

theorem Formalism.MainNotions.Gaps.MI.isUnitri_pow {A : Matrix (Fin k) (Fin k) F} (hA : IsUnitri A) (d : ℕ) :
    IsUnitri (A ^ d) := by sorry
