-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_StabIntSh__p_ne_152ee9235631
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:24:22.464485+00:00
-- url     : https://prove2.me/submissions/3a7afc5c-88ca-4abc-83cb-028bcb7eabcc

import Mathlib
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
import Theorems.hex_83.hex_63.Thm_Formalism_L2_SG_Pf_StabIntSh_cc_eq
import Theorems.hex_8a.hex_08.Thm_Formalism_L2_SG_Pf_StabIntSh_cc_unit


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
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA
namespace Formalism.L2.SG.Pf.StabIntSh
theorem _root_.solution : γp δ p ≠ 0 := by
  intro h0
  have hu := cc_unit δ M hA p
  rw [cc_eq, h0, map_zero] at hu
  exact not_isUnit_zero hu
end Formalism.L2.SG.Pf.StabIntSh
