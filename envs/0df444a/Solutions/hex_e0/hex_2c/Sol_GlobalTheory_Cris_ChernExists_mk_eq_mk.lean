-- Prove2me | solution 1 for GlobalTheory.Cris.ChernExists.mk_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:59:47.785133+00:00
-- url     : https://prove2.me/submissions/f84ea503-08c4-413c-af21-d964fea82788

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_Cris_ChernExists_exp_add
import Theorems.hex_39.hex_12.Thm_GlobalTheory_Cris_ChernExists_exp_map
import Theorems.hex_d0.hex_4e.Thm_GlobalTheory_Cris_ChernExists_exp_inj
import Theorems.hex_7d.hex_95.Thm_P2M_GlobalTheory_Cris_ChernExists_isUnit_of___eb41e8e991fb
import Theorems.hex_2e.hex_75.Thm_GlobalTheory_Cris_ChernExists_exists_log
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)
namespace GlobalTheory.Cris.ChernExists
theorem _root_.solution (u u' : ∀ T T' : C, (T ⟶ T') → (G.obj T').B) (ℓ ℓ' : Z2 (G ⋙ O γ s))
    (w : ∀ T : C, (G.obj T).B₀) (hw : ∀ T, IsUnit (w T))
    (hu : ∀ T T' φ, IsUnit ((G.obj T').π (u T T' φ)))
    (e : ∀ T T' φ, (G.obj T').π (u' T T' φ) * (G.map φ).φ₀ (w T) = w T' * (G.obj T').π (u T T' φ))
    (h : ∀ T T' T'' φ ψ, (ℓ.1 T T' T'' φ ψ : (G.obj T'').B) ∈ (G.obj T'').J ∧
        dpExp (G.obj T'').δ (ℓ.1 T T' T'' φ ψ) * u T T'' (φ ≫ ψ) =
          (G.map ψ).φ (u T T' φ) * u T' T'' ψ)
    (h' : ∀ T T' T'' φ ψ, (ℓ'.1 T T' T'' φ ψ : (G.obj T'').B) ∈ (G.obj T'').J ∧
        dpExp (G.obj T'').δ (ℓ'.1 T T' T'' φ ψ) * u' T T'' (φ ≫ ψ) =
          (G.map ψ).φ (u' T T' φ) * u' T' T'' ψ) :
    CatCoh.H2.mk _ ℓ' = CatCoh.H2.mk _ ℓ := by
  choose W hW using fun T ↦ (G.obj T).surj (w T)
  choose f hf h2 using fun T T' (φ : T ⟶ T') ↦
    exists_log (G.obj T') (a := u' T T' φ * (G.map φ).φ (W T)) (b := W T' * u T T' φ)
      (by rw [map_mul, hW]; exact (hw _).mul (hu _ _ _))
      (by rw [map_mul, map_mul, ← (G.map φ).comm, hW, hW, e])
  refine CatCoh.H2.mk_eq_mk.2 ⟨f, ?_⟩
  funext T T' T'' φ ψ
  obtain ⟨m, e4⟩ := h T T' T'' φ ψ
  obtain ⟨m', e5⟩ := h' T T' T'' φ ψ
  have key : ∀ l l' : (G.obj T'').B, l ∈ (G.obj T'').J → l' ∈ (G.obj T'').J →
      dpExp (G.obj T'').δ l * u T T'' (φ ≫ ψ) = (G.map ψ).φ (u T T' φ) * u T' T'' ψ →
      dpExp (G.obj T'').δ l' * u' T T'' (φ ≫ ψ) = (G.map ψ).φ (u' T T' φ) * u' T' T'' ψ →
      (G.map ψ).φ (f T T' φ) - f T T'' (φ ≫ ψ) + f T' T'' ψ = l' - l := by
    intro l l' m m' e4 e5
    have m1 := (G.map ψ).mem (hf T T' φ)
    have k : (G.map ψ).φ (f T T' φ) + f T' T'' ψ + l = l' + f T T'' (φ ≫ ψ) := by
      refine exp_inj _ (add_mem (add_mem m1 (hf ..)) m) (add_mem m' (hf ..)) ?_
      rw [exp_add _ (add_mem m1 (hf ..)) m, exp_add _ m1 (hf ..), exp_add _ m' (hf ..),
        ← exp_map _ (hf ..)]
      have e1 := congrArg (G.map ψ).φ (h2 T T' φ)
      have e2 := h2 T' T'' ψ
      have e3 := h2 T T'' (φ ≫ ψ)
      simp only [map_mul] at e1
      rw [G.map_comp, Thick.comp_φ] at e3
      have hWu : ∀ T, IsUnit (W T) := fun T ↦ isUnit_of_π _ (by rw [hW]; exact hw _)
      have hU : IsUnit (W T'' * u T T'' (φ ≫ ψ) * (G.map ψ).φ (W T')) :=
        ((hWu _).mul (isUnit_of_π _ (hu _ _ _))).mul ((hWu _).map _)
      refine hU.mul_right_cancel ?_
      linear_combination
        (G.map ψ).φ (dpExp _ (f T T' φ)) * dpExp _ (f T' T'' ψ) * W T'' * (G.map ψ).φ (W T') * e4 +
        dpExp _ (f T' T'' ψ) * W T'' * u T' T'' ψ * e1 +
        (G.map ψ).φ (u' T T' φ) * (G.map ψ).φ ((G.map φ).φ (W T)) * e2 -
        (G.map ψ).φ ((G.map φ).φ (W T)) * (G.map ψ).φ (W T') * e5 -
        dpExp _ l' * (G.map ψ).φ (W T') * e3
    linear_combination k
  exact key _ _ m m' e4 e5
end GlobalTheory.Cris.ChernExists
