-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.eq_specMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:12.100728+00:00
-- url     : https://prove2.me/submissions/b2e96c02-1fb8-42e0-8035-4142c156fc81

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_specMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O : Type} [CommRing O] {X : Scheme.{0}} {V : X.Opens}
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (hV : IsAffineOpen V) {B : Type} [CommRing B] (y : Spec (CommRingCat.of B) ⟶ X)
    (h : ⊤ ≤ y ⁻¹ᵁ V) : Spec.map (CommRingCat.ofHom (GlobalTheory.Cris.evalAt y V h)) ≫ hV.fromSpec = y := by
  have hr : Set.range y ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact h (show x ∈ (⊤ : (Spec (CommRingCat.of B)).Opens) from trivial)
  let u := IsOpenImmersion.lift hV.fromSpec y hr
  have hu : u ≫ hV.fromSpec = y := IsOpenImmersion.lift_fac _ _ _
  have e : y = Spec.map (CommRingCat.ofHom (Spec.preimage u).hom) ≫ hV.fromSpec := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, hu]
  rw [evalAt_specMap hV _ y e h]
  exact e.symm
end GlobalTheory.CompanionTheory.ChartAlg
