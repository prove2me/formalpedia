-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:54.857809+00:00
-- url     : https://prove2.me/submissions/4b8b6642-eb02-4c5a-9c58-c72dbe7449f1

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_40.hex_ef.Thm_GlobalTheory_ExpFieldCompare_sum_regroup
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {R : Type} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  {V₀ V V' W W' : Type} [AddCommGroup V₀] [Module R V₀] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module F V'] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module F W']
  {J : Type} {P₀ P P' : J → Type} [∀ j, AddCommGroup (P₀ j)] [∀ j, Module R (P₀ j)]
  [∀ j, AddCommGroup (P j)] [∀ j, Module K (P j)] [∀ j, AddCommGroup (P' j)] [∀ j, Module F (P' j)]
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (X : Submodule R (V₀ × ∀ j, P₀ j))
    (ρ : V₀ →ₛₗ[algebraMap R K] V) (ρ' : ∀ j, P₀ j →ₛₗ[algebraMap R K] P j)
    (a : V →ₛₗ[algebraMap K F] V')
    (b : ∀ j, P j →ₛₗ[algebraMap K F] P' j) (hb : ∀ j, IsExtension (b j))
    (π : ∀ j, W →ₗ[K] P j) (E : V → W → Prop)
    (hE : ∀ v w, E v w ↔ ∃ r : R, r ≠ 0 ∧ ∃ x ∈ X, ρ x.1 = algebraMap R K r • v ∧
      ∀ j, ρ' j (x.2 j) = algebraMap R K r • π j w)
    (v : V') (s : ∀ j, P' j)
    (desc : ∀ (ℓ : F →ₗ[K] K) (Λ : ∀ j, P' j →+ P j), (∀ j, IsCoord (b j) ℓ (Λ j)) →
      ∃ w, ∀ j, π j w = Λ j (s j)) :
    (∃ (n : ℕ) (c : Fin n → F) (x : Fin n → V₀ × ∀ j, P₀ j), (∀ i, x i ∈ X) ∧
      v = ∑ i, c i • a (ρ (x i).1) ∧ ∀ j, s j = ∑ i, c i • b j (ρ' j ((x i).2 j))) ↔
    ∃ (n : ℕ) (c : Fin n → F) (u : Fin n → V) (w : Fin n → W), (∀ i, E (u i) (w i)) ∧
      v = ∑ i, c i • a (u i) ∧ ∀ j, s j = ∑ i, c i • b j (π j (w i)) := by
  classical
  constructor
  · rintro ⟨n, c, x, hx, e₁, e₂⟩
    let B := Module.Basis.ofVectorSpace K F
    let S := Finset.univ.biUnion fun i => (B.repr (c i)).support
    let q : Fin S.card → _ := fun l => (S.equivFin.symm l).1
    have hc : ∀ i, c i = ∑ l, B.coord (q l) (c i) • B (q l) := fun i => by
      have hS : (B.repr (c i)).support ⊆ S := fun t ht => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩
      conv_lhs => rw [← B.linearCombination_repr (c i), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hS _ (by simp), ← Finset.sum_coe_sort,
        ← S.equivFin.symm.sum_comp]
      rfl
    choose Λ hΛ using fun l j => (hb j).coord (B.coord (q l))
    choose w hw using fun l => desc _ (Λ l) (hΛ l)
    have hw' : ∀ l j, π j (w l) = ∑ i, B.coord (q l) (c i) • ρ' j ((x i).2 j) := fun l j => by
      rw [hw, e₂, map_sum]
      exact Finset.sum_congr rfl fun i _ => hΛ l j _ _
    refine ⟨S.card, fun l => B (q l), fun l => ∑ i, B.coord (q l) (c i) • ρ (x i).1, w, fun l => ?_,
      e₁.trans (sum_regroup a c _ _ hc _), fun j => ?_⟩
    · obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
        (fun i => B.coord (q l) (c i))
      choose m hm using hr
      refine (hE _ _).2 ⟨r, nonZeroDivisors.coe_ne_zero r, ∑ i, m i • x i,
        Submodule.sum_mem _ fun i _ => X.smul_mem _ (hx i), ?_, fun j => ?_⟩
      · rw [Finset.smul_sum, Prod.fst_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Prod.smul_fst, map_smulₛₗ, hm, smul_smul, Algebra.smul_def]
      · rw [hw', Finset.smul_sum, Prod.snd_sum, Finset.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Prod.smul_snd, Pi.smul_apply, map_smulₛₗ, hm, smul_smul, Algebra.smul_def]
    · simp only [hw']
      exact (e₂ j).trans (sum_regroup (b j) c _ _ hc _)
  · rintro ⟨n, c, u, w, h, e₃, e₄⟩
    choose r hr x hx e₁ e₂ using fun i => (hE _ _).1 (h i)
    have hr' : ∀ i, algebraMap K F (algebraMap R K (r i)) ≠ 0 := fun i => by
      rw [map_ne_zero]; exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (hr i)
    refine ⟨n, fun i => c i * (algebraMap K F (algebraMap R K (r i)))⁻¹, x, hx, e₃.trans ?_,
      fun j => (e₄ j).trans ?_⟩
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [e₁, map_smulₛₗ, smul_smul, inv_mul_cancel_right₀ (hr' i)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [e₂, map_smulₛₗ, smul_smul, inv_mul_cancel_right₀ (hr' i)]
end GlobalTheory.ExpFieldCompare
