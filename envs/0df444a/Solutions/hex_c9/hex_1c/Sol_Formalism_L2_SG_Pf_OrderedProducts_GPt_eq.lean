-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.GPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:23:50.641152+00:00
-- url     : https://prove2.me/submissions/d759d297-1477-48c5-b3ed-c2e96918b0a3

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_e7.hex_42.Thm_Formalism_L2_SG_Pf_OrderedProducts_dlast_eq
import Theorems.hex_1f.hex_0e.Thm_Formalism_L2_SG_Pf_OrderedProducts_dr_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.SG.Pf.OrderedProducts
theorem _root_.solution (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)) : GPt (T * T') (toPts w) = Gglob D T T' w := by
  unfold GPt Gglob
  rw [dlast_eq, dr_eq, Formalism.BasicNotions.Examples₂.star_eq_conj (H := D.host), Formalism.BasicNotions.Examples₂.star_eq_conj (H := D.host), Nat.cast_mul]
end Formalism.L2.SG.Pf.OrderedProducts
