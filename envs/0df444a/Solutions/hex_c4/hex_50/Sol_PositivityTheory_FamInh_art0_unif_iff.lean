-- Prove2me | solution 1 for PositivityTheory.FamInh.art0_unif_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:22.992724+00:00
-- url     : https://prove2.me/submissions/34a722df-9a4d-402e-bf0f-fcfff23aa0ba

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_b1.hex_77.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinA
import Definitions.hex_30.hex_f5.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinKer
import Definitions.hex_ab.hex_85.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
import Theorems.hex_9d.hex_7f.Thm_PositivityTheory_FamInh_unif_frob
import Theorems.hex_00.hex_cd.Thm_PositivityTheory_FamInh_art0_unit_iff
import Theorems.hex_56.hex_ac.Thm_GroundTheory_Global_exists_ord_eq_one_valued
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_c4.hex_a4.Thm_ReciprocityTheory_Gal_isFrob_mul_of_mem_Ine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal
open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory PositivityTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
variable {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
namespace PositivityTheory.FamInh
theorem _root_.solution (hA : IsPlaceOver A v) (g : Gab E Ω) :
    (∃ x, IsUnifAt v x ∧ art0 E Ω (localIdele E v x) = g) ↔
      ∃ σ : G E Ω, IsFrob (F := E) A (normV v) σ ∧ toAb E Ω σ = g := by
  obtain ⟨π, hπ, hπv⟩ := exists_ord_eq_one_valued v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨F, hF⟩ := exists_isFrob hA
    have hu : IsUnitAt v (π⁻¹ * x) := by
      unfold IsUnitAt
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hπv, hx, inv_mul_cancel₀ WithZero.exp_ne_zero]
    obtain ⟨ι, hι, e⟩ := Subgroup.mul_mem _ (unif_frob hA hπ hF) ((art0_unit_iff hA _).1 ⟨_, hu, rfl⟩)
    refine ⟨F * ι, isFrob_mul_of_mem_Ine hF hι, ?_⟩
    rw [map_mul, e, map_mul, map_mul, map_inv, map_inv]
    group
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨u, hu, e⟩ := (art0_unit_iff hA _).2 (unif_frob hA hπ hσ)
    refine ⟨π * u⁻¹, ?_, ?_⟩
    · unfold IsUnifAt
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hπv, hu, inv_one, mul_one]
    · rw [map_mul, map_mul, map_inv, map_inv, e]
      group
end PositivityTheory.FamInh
