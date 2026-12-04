-- Prove2me | solution 1 for P2M_GlobalTheory_HodgeCoh_isIso___app_0242f1fb4d0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:45:54.403133+00:00
-- url     : https://prove2.me/submissions/2fb747f5-8b44-4e30-a3fa-a2d442e3e8a0

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_5e.hex_f1.Thm_GlobalTheory_HodgeCoh_isIso_map_homOfLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {X : Scheme.{0}} (V U : X.Opens) (h : U ≤ V) : IsIso (V.ι.app U) := by
  rw [Scheme.Opens.ι_app]
  refine isIso_map_homOfLE _ ?_
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.2 h
end GlobalTheory.HodgeCoh
