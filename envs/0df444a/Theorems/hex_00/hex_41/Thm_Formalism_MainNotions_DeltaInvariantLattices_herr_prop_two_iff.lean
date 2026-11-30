-- Prove2me | Theorems.hex_00.hex_41.Thm_Formalism_MainNotions_DeltaInvariantLattices_herr_prop_two_iff
-- name    : Formalism.MainNotions.DeltaInvariantLattices.herr_prop_two_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:13:21.830969+00:00
-- url     : https://prove2.me/theorems/004109f2-7177-5d15-ad43-d03c9fa769df
-- title:
--   Delta Invariant Lattices: herr prop two iff
-- statement:
--   The Delta Invariant Lattices construction uses the herr prop two iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DeltaInvariantLattices.lean#L707-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DeltaInvariantLattices.lean#L707-L716

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations PowerSeries Module TensorProduct

theorem Formalism.MainNotions.DeltaInvariantLattices.herr_prop_two_iff (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : prop2 D HW F ↔ Pr2a D HW F ∧ Pr2b D HW F ∧ Pr2c D HW F ∧ Pr2d D HW F := by sorry
