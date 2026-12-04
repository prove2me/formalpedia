-- Prove2me | Theorems.hex_47.hex_dc.Thm_Formalism_L2_SG_Pf_StabShape_lL_eq
-- name    : Formalism.L2.SG.Pf.StabShape.lL_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:28.819808+00:00
-- url     : https://prove2.me/theorems/47dcb96c-1fb0-59cb-bf3c-346122702233
-- title:
--   Stab Shape: l L eq
-- statement:
--   The Stab Shape construction uses the l L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L16-L20

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
variable {E K : Type*} [Field E] [CommRing K] {r : ℕ}

theorem Formalism.L2.SG.Pf.StabShape.lL_eq (ι : E →+* K) (cj : K →+* K) (Dd : Fin (r + 1) → K) (a : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    lL ι cj Dd a = Matrix.diagonal (fun i => cj (Dd i)) * a.map ι *
      Matrix.diagonal (fun i => Ring.inverse (cj (Dd i))) := by sorry
