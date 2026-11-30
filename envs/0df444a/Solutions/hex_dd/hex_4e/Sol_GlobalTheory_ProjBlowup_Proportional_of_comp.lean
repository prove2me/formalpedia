-- Prove2me | solution 1 for GlobalTheory.ProjBlowup.Proportional.of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:17:36.602319+00:00
-- url     : https://prove2.me/submissions/c1d6046a-72be-459a-972f-0329a0e6c78f

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Proportional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.ProjBlowup
variable {R : Type} [CommRing R] {X W T : Scheme.{0}} {L : LB X} {m : ℕ}
namespace GlobalTheory.ProjBlowup
namespace Proportional
theorem _root_.solution {σ : Fin (m + 1) → L.Sec} {g : W ⟶ X} {ψ : W ⟶ PSpace R m} (d : T ⟶ W)
    [IsSchemeTheoreticallyDominant d] [QuasiCompact d] (h : Proportional σ (d ≫ g) (d ≫ ψ)) :
    Proportional σ g ψ := by
  intro A k hk i hi j
  apply d.app_injective A
  rw [Scheme.Hom.app_eq_appLE, map_mul, appLE_appLE, appLE_appLE, appLE_pullRatio]
  exact h _ k _ i _ j
end Proportional
end GlobalTheory.ProjBlowup
