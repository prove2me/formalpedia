-- Prove2me | Theorems.hex_0c.hex_de.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_DetH_eq_zero_of_trB
-- name    : Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.DetH.eq_zero_of_trB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:48:27.103681+00:00
-- url     : https://prove2.me/theorems/0cdefc2c-d228-542a-a455-c01803001e3b
-- title:
--   Det H: eq zero of tr B
-- statement:
--   The Det H construction uses the eq zero of tr B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/TrDetPfH.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/TrDetPfH.lean#L33-L52

import Mathlib
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Definitions.hex_2f.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TrDetPfH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.DetH
variable {D : D7}
variable (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.DetH.eq_zero_of_trB {x : (VS D).V} (hx : x ∈ X.Lb)
    (h : ∀ y ∈ X.Lb, Algebra.trace ℚ D.host.E ((VS D).hT x y) = 0) : x = 0 := by sorry
