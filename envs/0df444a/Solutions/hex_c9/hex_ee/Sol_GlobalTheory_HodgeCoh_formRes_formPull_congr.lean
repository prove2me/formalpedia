-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.formRes_formPull_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:39:59.385219+00:00
-- url     : https://prove2.me/submissions/a5d96e97-1031-4d00-ac2b-e6796516c621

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
theorem _root_.solution {k : Type} [CommRing k] {X Y : Scheme.{0}} {s : X ⟶ Sp k}
    {t : Y ⟶ Sp k} {m m' : Y ⟶ X} (e : m = m') (hm : m ≫ s = t) (hm' : m' ≫ s = t)
    (U : X.Opens) (h : m' ⁻¹ᵁ U ≤ m ⁻¹ᵁ U) (j : ℕ) (x : OmU s U j) :
    formRes t h j (formPull hm U j x) = formPull hm' U j x := by
  subst e
  exact formRes_refl t _ _
end GlobalTheory.HodgeCoh
