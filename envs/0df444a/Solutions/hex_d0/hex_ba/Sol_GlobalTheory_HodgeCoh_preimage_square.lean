-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.preimage_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:37:33.49809+00:00
-- url     : https://prove2.me/submissions/136998d1-db1f-4798-b932-9a372bd7e662

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull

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
theorem _root_.solution {X Y Z W : Scheme.{0}} {a : Y ⟶ Z} {b : Z ⟶ X} {c : Y ⟶ W} {d : W ⟶ X}
    (e : a ≫ b = c ≫ d) (U : X.Opens) : c ⁻¹ᵁ (d ⁻¹ᵁ U) = a ⁻¹ᵁ (b ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, e]
end GlobalTheory.HodgeCoh
