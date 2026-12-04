-- Prove2me | Theorems.hex_34.hex_16.Thm_Formalism_L2_SG_Pf_AtPt_zhat_loc
-- name    : Formalism.L2.SG.Pf.AtPt.zhat_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:24:14.193151+00:00
-- url     : https://prove2.me/theorems/34169dd7-bb5d-5a4f-9aba-02936dfdc228
-- title:
--   At Pt: zhat loc
-- statement:
--   The At Pt construction uses the zhat loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L278-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L278-L286

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {D : D7}

theorem Formalism.L2.SG.Pf.AtPt.zhat_loc (Z : LocDat D) (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (Tn T'n : ℕ) (p : PlF D)
    (a b : Fin (D.R.rS + 1)) :
    (locH Z p).Zhat (locTerm Z p Λ F F' Tn T'n).f (locTerm Z p Λ F F' Tn T'n).f' a b =
      (sgnP' D p b * frFac Z.δ p b) * (D.s.atP p).cj (sgnP D p a * frFac Z.δ p a) *
        (D.s.atP p).ιE ((ZhatL F F' *
          ((admXi D Λ F F')⁻¹).map (algebraMap (𝓞 D.host.E) D.host.E)) a b) := by sorry
