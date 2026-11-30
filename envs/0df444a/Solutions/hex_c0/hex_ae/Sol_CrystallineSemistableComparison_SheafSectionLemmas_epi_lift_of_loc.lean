-- Prove2me | solution 1 for CrystallineSemistableComparison.SheafSectionLemmas.epi_lift_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:11:53.590255+00:00
-- url     : https://prove2.me/submissions/9f05dc54-fe25-4f20-aa24-f39146469ce3

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_ef.hex_50.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SheafSectionLemmas
import Theorems.hex_47.hex_a7.Thm_CrystallineSemistableComparison_SheafSectionLemmas_loc_mono
import Theorems.hex_ce.hex_a0.Thm_CrystallineSemistableComparison_SheafSectionLemmas_epi_of_loc
import Theorems.hex_bb.hex_78.Thm_CrystallineSemistableComparison_SheafSectionLemmas_sec_map_comp
import Theorems.hex_a6.hex_6b.Thm_CrystallineSemistableComparison_SheafSectionLemmas_sec_map_injective_of_mono
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.SheafSectionLemmas
open GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.SheafSectionLemmas
theorem _root_.solution {X Y Z : Shv R} (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0)
    (h : ∀ (U : Scheme.{0}) (y : Sec Y U), Sec.map g y = 0 →
      Loc U fun V k => ∃ x : Sec X V, Sec.map f x = Sec.res k y) :
    Epi (kernel.lift g f w) := by
  apply epi_of_loc
  intro U y
  have hy : Sec.map g (Sec.map (kernel.ι g) y) = 0 := by
    rw [← sec_map_comp, kernel.condition]; rfl
  refine loc_mono (h U _ hy) fun V k ⟨x, hx⟩ => ⟨x, ?_⟩
  apply sec_map_injective_of_mono (kernel.ι g)
  rw [← sec_map_comp, kernel.lift_ι, hx, GlobalTheory.EtC.CupSpec.map_res]
end CrystallineSemistableComparison.SheafSectionLemmas
