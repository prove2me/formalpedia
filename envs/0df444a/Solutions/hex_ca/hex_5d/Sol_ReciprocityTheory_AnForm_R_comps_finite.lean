-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.comps_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:48:11.631084+00:00
-- url     : https://prove2.me/submissions/8dda84f7-307f-4f0e-888e-ec65823f6ff0

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace IrreducibleComponentPreimages
noncomputable section
section Top
variable {α : Type*} [TopologicalSpace α]
private theorem isIrreducible_preimage_coe_of_subset (T D : Set α) (hDT : D ⊆ T) (hD : IsIrreducible D) :
    IsIrreducible ((↑) ⁻¹' D : Set T) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := hD.1
    exact ⟨⟨y, hDT hy⟩, hy⟩
  · intro u v hu hv hau hbv
    obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
    obtain ⟨a, ha, hau⟩ := hau
    obtain ⟨b, hb, hbv⟩ := hbv
    obtain ⟨c, hc, hcu, hcv⟩ := hD.2 u' v' hu' hv' ⟨a.1, ha, hau⟩ ⟨b.1, hb, hbv⟩
    exact ⟨⟨c, hDT hc⟩, hc, hcu, hcv⟩
end Top
variable {W : Scheme.{0}}
section Chart
variable {s : W ⟶ Spec (.of ℂ)}
end Chart
end
end ReciprocityTheory.AnForm.R
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace IrreducibleComponentPreimages
noncomputable section
variable {α : Type*} [TopologicalSpace α]
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution [NoetherianSpace α] (T : Set α) : (comps T).Finite := by
  have hfin : (irreducibleComponents T).Finite := NoetherianSpace.finite_irreducibleComponents
  refine (hfin.image (fun S : Set T => ((↑) '' S : Set α))).subset ?_
  intro C hC
  have hC' : Maximal (fun C => IsIrreducible C ∧ C ⊆ T) C := hC
  have himg : ((↑) '' ((↑) ⁻¹' C : Set T) : Set α) = C := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 hC'.1.2]
  refine ⟨(↑) ⁻¹' C, ⟨isIrreducible_preimage_coe_of_subset T C hC'.1.2 hC'.1.1, fun S hS hCS => ?_⟩, himg⟩
  have hSI : IsIrreducible ((↑) '' S : Set α) := hS.image _ continuous_subtype_val.continuousOn
  have hle := hC'.2 ⟨hSI, by rintro _ ⟨z, -, rfl⟩; exact z.2⟩
    (by rw [← himg]; exact Set.image_mono hCS)
  intro z hz
  exact hle ⟨z, hz, rfl⟩
end ReciprocityTheory.AnForm.R
