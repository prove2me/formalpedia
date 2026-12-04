-- Prove2me | solution 1 for GlobalTheory.Mean4O.dense_preimage_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:13:48.462481+00:00
-- url     : https://prove2.me/submissions/4daa983d-3209-4a75-b09c-bf0a682f06ad

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_Mean4O_GeomPt_push_surjective
import Theorems.hex_97.hex_d2.Thm_GlobalTheory_Mean4O_eq_of_specializes_of_finite
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_Mean4O_isProper_of_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {p : X ⟶ Sp k} {q : X' ⟶ Sp k} {ι : k →+* AlgebraicClosure ℚ}
  {N : ℕ}
namespace GlobalTheory.Mean4O
theorem _root_.solution [IsIntegral X] [IsIntegral X'] (hX : IsArithVar p N) {N' : ℕ} (hX' : IsArithVar q N')
    (π : X' ⟶ X) (hπ : π ≫ p = q) [Surjective π] (hd : 0 < π.residueDegree (genericPoint X')) {Z : Set (GeomPt p ι)}
    (hZ : Dense (GeomPt.base '' Z)) : Dense (GeomPt.base '' (GeomPt.push π hπ ⁻¹' Z)) := by
  have := isProper_of_comp hX hX' π hπ
  let W := closure (GeomPt.base '' (GeomPt.push π hπ ⁻¹' Z))
  have h₁ : GeomPt.base '' Z ⊆ π '' W := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', rfl⟩ := GeomPt.push_surjective π hπ z
    exact ⟨z'.base, subset_closure ⟨z', hz, rfl⟩, rfl⟩
  obtain ⟨w, hw, e⟩ : π (genericPoint X') ∈ π '' W :=
    closure_minimal h₁ (π.isClosedMap _ isClosed_closure) (hZ _)
  have hf : (π.residueFieldMap (genericPoint X')).hom.Finite :=
    let _ := (π.residueFieldMap (genericPoint X')).hom.toAlgebra
    Module.finite_of_finrank_pos hd
  obtain rfl := eq_of_specializes_of_finite π (genericPoint_specializes w) e hf
  exact fun x => (genericPoint_specializes x).mem_closed isClosed_closure hw
end GlobalTheory.Mean4O
