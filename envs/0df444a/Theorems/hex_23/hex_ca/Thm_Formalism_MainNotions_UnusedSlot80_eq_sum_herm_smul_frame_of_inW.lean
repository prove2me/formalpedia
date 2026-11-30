-- Prove2me | Theorems.hex_23.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_eq_sum_herm_smul_frame_of_inW
-- name    : Formalism.MainNotions.UnusedSlot80.eq_sum_herm_smul_frame_of_inW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:40:29.532729+00:00
-- url     : https://prove2.me/theorems/23caf5ff-2e65-4e53-9548-6e245003f853
-- title:
--   Unused Slot80: eq sum herm smul frame of in W
-- statement:
--   The Unused Slot80 construction uses the eq sum herm smul frame of in W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L548-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L548-L551

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open WachFrobeniusLattice

theorem Formalism.MainNotions.UnusedSlot80.eq_sum_herm_smul_frame_of_inW {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) :
    IsAdicComplete (Ideal.span {((((P.PD K).p : ℕ) : ↥(OL LL)))}) ↥(OL LL) := by sorry
