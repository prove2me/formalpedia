-- Prove2me | solution 1 for GlobalTheory.ThetaFamily.IsFibreFrame.ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:40:33.683052+00:00
-- url     : https://prove2.me/submissions/21513687-c305-49a7-8570-8e82845281e0

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
import Theorems.hex_d9.hex_24.Thm_GlobalTheory_ThetaFamily_exists_chart_point
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Topology
open Filter
open GlobalTheory GlobalTheory.ThetaFamily
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G}
variable {y : Sp ℂ ⟶ S} {e : (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} {θ θ' : (Fin g → ℂ) → ℂ} {fr : L.L.ι → (Fin g → ℂ) → ℂ}
namespace GlobalTheory.ThetaFamily
namespace IsFibreFrame
theorem _root_.solution (h : IsFibreFrame L y e θ fr) (he : ∀ z, e z ≫ G.hom = y) (hθ : θ ≠ 0) {V : S.Opens}
    {θ₀ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.L.U j)} (hV : SpansFibre L y V θ₀) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ j z, ⊤ ≤ e z ⁻¹ᵁ L.L.U j →
      fr j z * a⁻¹ * θ z = valAt' (e z) (G.hom ⁻¹ᵁ V ⊓ L.L.U j) (θ₀ j) := by
  obtain ⟨-, h2, -, -, s, hs⟩ := h
  obtain ⟨a, ha⟩ := hV s
  have key : ∀ j z, ⊤ ≤ e z ⁻¹ᵁ L.L.U j → θ z * fr j z = a * valAt' (e z) (G.hom ⁻¹ᵁ V ⊓ L.L.U j) (θ₀ j) := by
    intro j z hz
    let x : Sp ℂ ⟶ pullback G.hom y := pullback.lift (e z) (𝟙 _) ((he z).trans (Category.id_comp _).symm)
    have h₁ : x ≫ pullback.fst _ _ = e z := pullback.lift_fst _ _ _
    have h₂ : x ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
    rw [← hs j z x h₁ h₂ hz, ha j x h₂ (by rw [h₁]; exact hz), h₁]
  have a0 : a ≠ 0 := fun h0 => hθ (funext fun z => by
    obtain ⟨j, hj⟩ := exists_chart_point L (e z)
    have e := key j z hj
    rw [h0, zero_mul] at e
    exact (mul_eq_zero.1 e).resolve_right (h2 j z hj))
  refine ⟨a, a0, fun j z hz => ?_⟩
  rw [mul_right_comm, mul_comm (fr j z), key j z hz]
  field_simp
end IsFibreFrame
end GlobalTheory.ThetaFamily
