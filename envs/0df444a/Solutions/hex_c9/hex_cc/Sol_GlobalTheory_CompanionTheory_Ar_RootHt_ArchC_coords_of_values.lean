-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.coords_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:59:02.455042+00:00
-- url     : https://prove2.me/submissions/a32ecce9-9dff-4b43-a8ae-d2ee680b5c9d

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_2f.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_mul
import Theorems.hex_5a.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_e5.hex_d6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_inv__0bab5998ece9
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
theorem _root_.solution (hξ : IsCptGen ξ) {z : Sp ℂ ⟶ X} {w : (Σ k, J k) → ℂ} (c : (k : K) → J k)
    (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (hv : ∀ c' : (k : K) → J k, ValAt ξ z ((∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩) (segreRatio c c' w)) :
    CoordsAt ξ y z w := by
  classical
  have V : ∀ k i, ValAt ξ z (y ⟨k, i⟩ / y ⟨k, c k⟩) (w ⟨k, i⟩ / w ⟨k, c k⟩) := by
    intro k i
    have h := hv (Function.update c k i)
    rw [← Finset.prod_div_distrib] at h
    unfold segreRatio at h
    have e1 : ∏ k', y ⟨k', Function.update c k i k'⟩ / y ⟨k', c k'⟩ = y ⟨k, i⟩ / y ⟨k, c k⟩ := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        rw [Function.update_of_ne hb, div_self (hy b)]
      · simp
    have e2 : ∏ k', w ⟨k', Function.update c k i k'⟩ / w ⟨k', c k'⟩ = w ⟨k, i⟩ / w ⟨k, c k⟩ := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        rw [Function.update_of_ne hb, div_self (hc b)]
      · simp
    rwa [e1, e2] at h
  refine ⟨fun k => ⟨c k, isUnit_iff_ne_zero.2 (hc k)⟩, fun k c₁ hu => ?_⟩
  have h1 : w ⟨k, c₁⟩ ≠ 0 := hu.ne_zero
  have hq : w ⟨k, c₁⟩ / w ⟨k, c k⟩ ≠ 0 := div_ne_zero h1 (hc k)
  have hy1 : y ⟨k, c₁⟩ ≠ 0 := by
    have h := val_ne_zero hξ (r := Units.mk0 _ hq) (V k c₁)
    exact (div_ne_zero_iff.1 h).1
  have hk := hy k
  have hck := hc k
  refine ⟨hy1, fun i => ⟨w ⟨k, i⟩ / w ⟨k, c₁⟩, ?_, by field_simp⟩⟩
  have h := val_mul (V k i) (val_inv₀ hq (V k c₁))
  convert h using 1 <;> field_simp
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
