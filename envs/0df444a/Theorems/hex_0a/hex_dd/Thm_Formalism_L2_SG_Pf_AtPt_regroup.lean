-- Prove2me | Theorems.hex_0a.hex_dd.Thm_Formalism_L2_SG_Pf_AtPt_regroup
-- name    : Formalism.L2.SG.Pf.AtPt.regroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:21:08.079588+00:00
-- url     : https://prove2.me/theorems/0addf659-738c-58f2-be99-68110640fd90
-- title:
--   At Pt: regroup
-- statement:
--   The At Pt construction uses the regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L352-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L352-L361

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.regroup (d d' : Fin n → R) (h : ∀ a, d' a * d a = 1) (L W B : Matrix (Fin n) (Fin n) R) :
    Matrix.diagonal d * (L * W * B) * Matrix.diagonal d =
      (Matrix.diagonal d * L * Matrix.diagonal d') * (Matrix.diagonal d * W * Matrix.diagonal d) *
        (Matrix.diagonal d' * B * Matrix.diagonal d) := by sorry
