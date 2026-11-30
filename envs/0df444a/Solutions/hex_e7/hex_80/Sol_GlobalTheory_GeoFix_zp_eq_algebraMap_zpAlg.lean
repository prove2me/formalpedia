-- Prove2me | solution 1 for GlobalTheory.GeoFix.zp_eq_algebraMap_zpAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:42:57.416489+00:00
-- url     : https://prove2.me/submissions/a12351ef-c405-4d8f-9f50-e3933c0e39b5

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePadicSpanOfPowPMulMem
import Theorems.hex_72.hex_e3.Thm_GlobalTheory_GeoFix_algebraMap_zp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
noncomputable section
open GlobalTheory GlobalTheory.GeoFix
namespace GlobalTheory.GeoFix
theorem _root_.solution {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω] (m : ℤ_[p]) :
    zp Ω m = @algebraMap ℤ_[p] Ω _ _ (zpAlg p Ω) m := by
  show _ = algebraMap (O0 p) Ω (algebraMap ℤ_[p] (O0 p) m)
  rw [zp, algebraMap_zp_eq, HahnSeries.C_apply]
end GlobalTheory.GeoFix
