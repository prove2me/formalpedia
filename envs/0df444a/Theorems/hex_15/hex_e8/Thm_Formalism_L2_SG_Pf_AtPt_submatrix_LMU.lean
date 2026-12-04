-- Prove2me | Theorems.hex_15.hex_e8.Thm_Formalism_L2_SG_Pf_AtPt_submatrix_LMU
-- name    : Formalism.L2.SG.Pf.AtPt.submatrix_LMU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:47:37.009509+00:00
-- url     : https://prove2.me/theorems/15e8a35a-0e99-573a-9771-a19e81399391
-- title:
--   At Pt: submatrix LMU
-- statement:
--   The At Pt construction uses the submatrix LMU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L978-L990
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L978-L990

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

theorem Formalism.L2.SG.Pf.AtPt.submatrix_LMU {L M U : Matrix (Fin n) (Fin n) R} (hL : IsLo L) (hU : IsUp U) {l : ℕ} (hl : l ≤ n) :
    (L * M * U).submatrix (Fin.castLE hl) (Fin.castLE hl) =
      L.submatrix (Fin.castLE hl) (Fin.castLE hl) * M.submatrix (Fin.castLE hl) (Fin.castLE hl) *
        U.submatrix (Fin.castLE hl) (Fin.castLE hl) := by sorry
