-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.fromSpec_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:59.726248+00:00
-- url     : https://prove2.me/submissions/636773bb-c721-4ef9-ac26-9b5fc7a1dc01

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_fromSpec
import Theorems.hex_fd.hex_7a.Thm_GlobalTheory_CompanionTheory_ChartAlg_top_le_fromSpec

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
theorem _root_.solution (q : X ⟶ Spec (CommRingCat.of O)) (hV : IsAffineOpen V) :
    hV.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (strV q V)) := by
  let u : Spec Γ(X, V) ⟶ Spec (CommRingCat.of O) := hV.fromSpec ≫ q
  let ψ : O →+* Γ(X, V) := (Spec.preimage u).hom
  have hψ : hV.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (ψ.comp (RingHom.id O))) := by
    rw [RingHom.comp_id, CommRingCat.ofHom_hom, Spec.map_preimage]
  have e : strV q V = ψ := by
    refine RingHom.ext fun a => ?_
    have := evalAt_base (B := Γ(X, V)) q (RingHom.id O) ψ hV.fromSpec hψ (top_le_fromSpec hV) a
    rw [evalAt_fromSpec] at this
    exact this
  rw [e, hψ, RingHom.comp_id]
end GlobalTheory.CompanionTheory.ChartAlg
