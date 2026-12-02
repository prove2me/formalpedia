-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormNaturality.pull_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:22.638819+00:00
-- url     : https://prove2.me/submissions/61a4796c-a02f-4c4d-8b4c-cfcd571fdd6d

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_2a.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB
import Theorems.hex_4a.hex_d8.Thm_CrystallineSemistableComparison_Onto_FormNaturality_form_mor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.FormNaturality
variable {K : Type} [Field K] {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)}
  {q : Y ⟶ Spec (CommRingCat.of K)}
namespace CrystallineSemistableComparison.Onto.FormNaturality
theorem _root_.solution (u : Y ⟶ Z) (hu : u ≫ p = q) {V : Z.Opens} {V' : Y.Opens} (hV : V' ≤ u ⁻¹ᵁ V)
    (h : ∀ T, inU q V' T → inU p V ((smS u hu).G.obj T)) {a : ℕ} (g₀ : Sec p V) (g : Fin a → Sec p V)
    (c : HV p V a a)
    (hc : Rep ((thFil (smFun Z p) (a : ℤ)).res (inU p V).ι) ((thFil (smFun Z p) ((a : ℤ) + 1)).res (inU p V).ι)
      ((cl p V).form g₀ g) c) :
    Rep ((thFil (smFun Y q) (a : ℤ)).res (inU q V').ι) ((thFil (smFun Y q) ((a : ℤ) + 1)).res (inU q V').ι)
      ((cl q V').form (phi u hu hV g₀) (fun j => phi u hu hV (g j))) ((morV u hu a h).pull a c) := by
  obtain ⟨f, hf, rfl, hfs⟩ := hc
  refine ⟨(morV u hu a h).pullC a f, ?_, rfl, fun s => ?_⟩
  · exact (CH.Mor.d_pullC _ a f).trans ((congrArg _ hf).trans (map_zero _))
  · have e1 := hfs (s ⋙ (morV u hu a h).G)
    rw [← form_mor u hu hV h g₀ g s]
    change Ideal.quotientMap _ (RingHom.id _) _ (f (s ⋙ (morV u hu a h).G)).1 = _
    rw [e1, Ideal.quotientMap_mk]
    rfl
end CrystallineSemistableComparison.Onto.FormNaturality
