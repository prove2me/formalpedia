-- Prove2me | Theorems.hex_3f.hex_73.Thm_Formalism_L2_SG_Pf_NcReal_JX_cAB_agree
-- name    : Formalism.L2.SG.Pf.NcReal.JX.cAB_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:33:45.388056+00:00
-- url     : https://prove2.me/theorems/3f73525e-055e-595e-adbb-7dcc69a68873
-- title:
--   JX: c AB agree
-- statement:
--   The JX construction uses the c AB agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L326-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L326-L339

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} {r k : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.cAB_agree (T : ℝ) (x x' : ∀ q : CBlk r, CSpc ι k q) (v : ι)
    (hX : ∀ q : LsNc5.LtPair r, x (Sum.inl (Sum.inl q)) = x' (Sum.inl (Sum.inl q)))
    (hR : ∀ c : Fin r, x (Sum.inl (Sum.inr c)) = x' (Sum.inl (Sum.inr c))) :
    WlocSk.NB.cA (chAt T x v).1 = WlocSk.NB.cA (chAt T x' v).1 ∧ WlocSk.NB.cB (chAt T x v).1 = WlocSk.NB.cB (chAt T x' v).1 := by sorry
