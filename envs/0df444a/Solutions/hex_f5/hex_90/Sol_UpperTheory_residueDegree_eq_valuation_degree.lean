-- Prove2me | solution 1 for UpperTheory.residueDegree_eq_valuation_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:43:03.652483+00:00
-- url     : https://prove2.me/submissions/a7e350f7-09f0-459f-a03e-55a927719cec

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_90.hex_96.Def_Development_AutomorphicArithmetic_DivisorFrames_ResidueDegreeEqValuationDegree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_1d.hex_ef.Thm_GlobalTheory_functionFieldMap_algebraMap
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres


section
open CategoryTheory AlgebraicGeometry IsLocalRing GlobalTheory GlobalTheory.ValCount GlobalTheory.TrueGeo
open scoped Classical
private theorem exists_stalk_equiv_valuation {X : Scheme.{0}} [IsIntegral X] {W : ValuationSubring X.functionField} {x : X}
    [ValuationRing (X.presheaf.stalk x)] (h : DominatesStalk W x) :
    ∃ e : X.presheaf.stalk x ≃+* W,
      ∀ a, (e a : X.functionField) = algebraMap _ X.functionField a := by
  obtain ⟨ψ, _, hψ⟩ := dominatesStalk_iff_exists_isLocalHom.mp h
  refine ⟨RingEquiv.ofBijective ψ ⟨fun a b e ↦ ?_, fun b ↦ ?_⟩, hψ⟩
  · apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    rw [← hψ, ← hψ, e]
  · obtain ⟨a, ha⟩ := h.range_eq_of_valuationRing.ge b.2
    exact ⟨a, Subtype.ext ((hψ a).trans ha)⟩
private theorem finrank_generalized_eigenspace_eq {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing A'] [IsLocalRing B']
    (f : A →+* B) (f' : A' →+* B') [IsLocalHom f] [IsLocalHom f'] (i : A ≃+* A') (j : B ≃+* B')
    (h : ∀ a, f' (i a) = j (f a)) :
    (letI := (ResidueField.map f).toAlgebra; Module.finrank (ResidueField A) (ResidueField B)) =
    (letI := (ResidueField.map f').toAlgebra; Module.finrank (ResidueField A') (ResidueField B')) := by
  letI := (ResidueField.map f).toAlgebra
  letI := (ResidueField.map f').toAlgebra
  refine Algebra.finrank_eq_of_equiv_equiv (ResidueField.mapEquiv i) (ResidueField.mapEquiv j) ?_
  ext a
  obtain ⟨a, rfl⟩ := residue_surjective a
  change residue _ (f' (i a)) = residue _ (j (f a))
  rw [h]
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing GlobalTheory GlobalTheory.ValCount GlobalTheory.TrueGeo
open scoped Classical
namespace UpperTheory
theorem _root_.solution :
    ∀ (X X' : Scheme.{0}) [IsIntegral X] [IsIntegral X'] (g : X' ⟶ X) (hg : g (genericPoint X') ⤳ genericPoint X) (ζ : X') (V : ValuationSubring X'.functionField), DominatesStalk V ζ → ValuationRing (X'.presheaf.stalk ζ) → ValuationRing (X.presheaf.stalk (g ζ)) → g.residueDegree ζ = vdeg (SmallSec.fnMap g hg) V := by
  intro X X' _ _ g hg ζ V hV h1 h2
  haveI : IsDominant g := ⟨by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro x
    exact (hg.trans (genericPoint_specializes x)).mem_closed isClosed_closure
      (subset_closure ⟨_, rfl⟩)⟩
  have e : SmallSec.fnMap g hg = functionFieldMap g := rfl
  rw [e]
  obtain ⟨j, hj⟩ := exists_stalk_equiv_valuation hV
  obtain ⟨i, hi⟩ := exists_stalk_equiv_valuation (hV.comap g)
  exact finrank_generalized_eigenspace_eq (g.stalkMap ζ).hom (vres (functionFieldMap g) V) i j fun a =>
    Subtype.ext (by rw [coe_vres, hi, hj, functionFieldMap_algebraMap])
end UpperTheory
