-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.span_val_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:53:51.243196+00:00
-- url     : https://prove2.me/submissions/82466754-6029-45ba-856c-6a19f53b98e6

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_6c.hex_f7.Thm_GlobalTheory_ZH_MinorBundle_mem_span_OO
import Theorems.hex_00.hex_68.Thm_GlobalTheory_ZH_MinorBundle_val_vecMul
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_ZH_DualLattice_mem_span_rows
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_ZH_RatModel_Cen_norm_val_le_one
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_ZH_RatModel_O_le_of_specializes
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_ZH_RatModel_gPt_specializes
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ZH_RatModel_norm_val_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J]
  {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z} {z ξ : M.Z}
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution (h : y (cPt p) = z) (hξ : Set.range (gPt p ≫ y) = {ξ}) {B : Matrix J J Ω}
    (hB : ∀ i j, B i j ∈ M.O ξ) :
    Submodule.span (OO p) ((fun (v : J → Ω) j => M.val (gPt p ≫ y) (v j)) ''
      (Submodule.span (M.O z) (Set.range B) : Submodule (M.O z) (J → Ω))) =
      Submodule.span (OO p) (Set.range (B.map (M.val (gPt p ≫ y)))) := by
  have hs : ξ ⤳ z := by
    obtain ⟨w, rfl⟩ : ξ ∈ Set.range (gPt p ≫ y) := hξ ▸ rfl
    exact RatModel.gPt_specializes h w
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (mem_span_rows _ _ _).1 hv
    exact (mem_span_OO _ _).2 ⟨_, fun i => RatModel.norm_val_le_one h (hc i),
      (val_vecMul (RatModel.specializes_of_range_eq hξ) (fun i => RatModel.O_le_of_specializes hs (hc i)) hB).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨B i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
end GlobalTheory.ZH.MinorBundle
