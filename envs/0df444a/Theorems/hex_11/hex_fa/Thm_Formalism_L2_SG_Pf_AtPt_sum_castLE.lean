-- Prove2me | Theorems.hex_11.hex_fa.Thm_Formalism_L2_SG_Pf_AtPt_sum_castLE
-- name    : Formalism.L2.SG.Pf.AtPt.sum_castLE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:58:00.730213+00:00
-- url     : https://prove2.me/theorems/11fadf38-4b35-576b-bfb5-e7dee47b026b
-- title:
--   At Pt: sum cast LE
-- statement:
--   The At Pt construction uses the sum cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L966-L976
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L966-L976

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.sum_castLE {l : ℕ} (hl : l ≤ n) (f : Fin n → R) (hf : ∀ c : Fin n, l ≤ c.val → f c = 0) :
    ∑ c, f c = ∑ c' : Fin l, f (Fin.castLE hl c') := by sorry
