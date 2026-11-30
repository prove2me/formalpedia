-- Prove2me | solution 1 for GlobalTheory.PullSharp.cube_pull_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:23:03.318126+00:00
-- url     : https://prove2.me/submissions/1e681118-9654-4895-ad5e-357acc97bb44

import Mathlib
import Definitions.hex_fe.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws3
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_GtBaseChangeSharp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_e4.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_thetaPull_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PullSharp
namespace GlobalTheory.PullSharp
theorem _root_.solution {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G]
    [GrpObj G'] [IsCommMonObj G'] (m : CubeMap G' G) (L : RigLB G) (c : CubicalStr G L) :
    ∃ (hL : (L.L.pull m.F).IsLB) (hr : (m.rigPull L.L L.rig).IsGen)
      (c' : CubicalStr G' (m.rigLB L hL hr)), c'.t = m.thetaPull L.L c.t := by
  obtain ⟨hL, hr, -, -⟩ := CubePf.cubePull S S' G G' m L c
  exact ⟨hL, hr, CubePf.cubical m L c hL hr, (CubePf.thetaPull_eq m L.L c.t).symm⟩
end GlobalTheory.PullSharp
