-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtLev.TanKill.L_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:05:37.215943+00:00
-- url     : https://prove2.me/submissions/c183258b-7149-405f-963e-020655570855

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsZeroPtEpsScalePt
import Definitions.hex_16.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalModuleActionLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev GlobalTheory.UPel.HT.EtLev.TanKill
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
namespace GlobalTheory.UPel.HT.EtLev.TanKill
theorem _root_.solution {O : Type} [Ring O] (L : O →+* Module.End k V) (n : ℤ) (u : V) : L (n : O) u = (n : k) • u := by
  rw [map_intCast, Module.End.intCast_apply, Int.cast_smul_eq_zsmul]
end GlobalTheory.UPel.HT.EtLev.TanKill
