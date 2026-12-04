-- Prove2me | Theorems.hex_2a.hex_49.Thm_Formalism_L2_SG_Pf_AtPt_modMat_blk
-- name    : Formalism.L2.SG.Pf.AtPt.modMat_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:49:58.047154+00:00
-- url     : https://prove2.me/theorems/2a49caed-1953-58f5-bac8-2faafad4d672
-- title:
--   At Pt: mod Mat blk
-- statement:
--   The At Pt construction uses the mod Mat blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L531-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L531-L538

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

theorem Formalism.L2.SG.Pf.AtPt.modMat_blk (Z : LocDat D) (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (a : Fin (D.R.rS + 1)) :
    blkMod Z.δ T T' p (1 + pSt w.1 a.val) (pSz w.1 a.val) (pTau w.1 a.val) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cf Z p a * cf Z p (sgF w a)) *
        twist p (pSz w.1 a.val) ((D.s.atP p).ιE (pTau w.1 a.val)) * Ring.inverse (qE p) -
      (if a = Fin.last D.R.rS ∧ sgF w (Fin.last D.R.rS) = Fin.last D.R.rS then tau0 p T T' else 0) := by sorry
