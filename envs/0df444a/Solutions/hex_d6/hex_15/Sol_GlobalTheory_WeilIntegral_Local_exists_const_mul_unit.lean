-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.Local.exists_const_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:36.393688+00:00
-- url     : https://prove2.me/submissions/fd7a09ac-c4ef-4af3-8c14-772d4f9781fb

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_52.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingIntegral
import Theorems.hex_b4.hex_d8.Thm_GlobalTheory_WeilIntegral_Local_inOpen_of_section
import Theorems.hex_ff.hex_2b.Thm_GlobalTheory_WeilIntegral_Local_section_comp
import Theorems.hex_09.hex_a3.Thm_GlobalTheory_WeilIntegral_Local_inOpen_generic
import Theorems.hex_80.hex_da.Thm_GlobalTheory_WeilIntegral_Local_exists_lift
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ef.hex_3d.Thm_GlobalTheory_Retract_section_comp
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_WeilIntegral_InOpen_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_b1.hex_d3.Thm_ReciprocityTheory_PGsh_Up_DeterminantValuationBounds_exists_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral GlobalTheory.WeilIntegral.Local
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C]
namespace GlobalTheory.WeilIntegral.Local
theorem _root_.solution (hΘ : HasCubeFn P.A) (hU : HasTrivialisingOpen P) (hT : TranslatesInto P)
    (hV : CubeValuesIntegral P) {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] [Module.Finite O B]
    [Module.Flat O B] (ψ₀ : B →ₐ[O] O) {N : ℕ} (hN : 1 ≤ N) {x y : specO O B ⟶ P.Gt} (hx : x ^ N = 1)
    (hy : y ^ N = 1) : ∃ (d : Cˣ) (u : Bˣ), ∀ ψ : B →ₐ[O] O,
      (weil P.A N (P.toA (ptMap ψ ≫ x)) (P.toA (ptMap ψ ≫ y)) : C) = d * algebraMap O C (ψ u) := by
  haveI := P.isLocalRing
  obtain ⟨x', hx', hxψ⟩ := exists_lift P ψ₀ hx
  obtain ⟨y', hy', hyψ⟩ := exists_lift P ψ₀ hy
  obtain ⟨U, hUs, hg⟩ := hU
  obtain ⟨Θ, hnat, hweil⟩ := hΘ (P.gen ⁻¹ᵁ U) hg
  obtain ⟨z₀, hz₀⟩ := hT U hUs (Fin N × Fin N) fun ij => ptMap ψ₀ ≫ (x' ^ (ij.1 : ℕ) * y' ^ (ij.2 : ℕ))
  obtain ⟨z, hz⟩ : ∃ z : specO O B ⟶ P.G, ptMap ψ₀ ≫ z = z₀ :=
    ⟨ptMap (Algebra.ofId O B) ≫ z₀, by rw [← Category.assoc, section_comp, Category.id_comp]⟩
  have hin : ∀ i j : ℕ, InOpen U (z * x' ^ i * y' ^ j) := fun i j => by
    refine inOpen_of_section ψ₀ ?_
    rw [_root_.mul_assoc, MonObj.comp_mul, hz, pow_eq_pow_mod i hx', pow_eq_pow_mod j hy']
    exact hz₀ (⟨_, Nat.mod_lt _ hN⟩, ⟨_, Nat.mod_lt _ hN⟩)
  have c₁ : ∀ i : ℕ, CubeIn U z (y' ^ i) y' x' := fun i a b c _ _ _ => by
    have := hin c (i * a + b)
    rwa [mul_right_comm, pow_add, pow_mul, ← _root_.mul_assoc] at this
  have c₂ : ∀ i : ℕ, CubeIn U z (x' ^ i) x' y' := fun i a b c _ _ _ => by
    have := hin (i * a + b) c
    rwa [pow_add, pow_mul, ← _root_.mul_assoc] at this
  choose d₁ u₁ h₁ using fun i => hV U Θ hnat B ⟨ψ₀⟩ _ _ _ _ (c₁ i)
  choose d₂ u₂ h₂ using fun i => hV U Θ hnat B ⟨ψ₀⟩ _ _ _ _ (c₂ i)
  refine ⟨(∏ i ∈ Finset.range N, d₁ i) / ∏ i ∈ Finset.range N, d₂ i,
    (∏ i ∈ Finset.range N, u₁ i) / ∏ i ∈ Finset.range N, u₂ i, fun ψ => ?_⟩
  let j : (specO O O ⟶ P.G) →* Pts P.A.A := P.exists_generic.choose
  let F : (specO O B ⟶ P.G) →* Pts P.A.A :=
    j.comp (MonoidHom.mk' (fun w => ptMap ψ ≫ w) fun a b => MonObj.comp_mul _ _ _)
  have hF : ∀ w, IsGeneric P (ptMap ψ ≫ w) (F w) := fun w => (P.exists_generic.choose_spec.2 _ _).2 rfl
  have ex : P.toA (ptMap ψ ≫ x) = F x' := congrArg j (hxψ ψ).symm
  have ey : P.toA (ptMap ψ ≫ y) = F y' := congrArg j (hyψ ψ).symm
  let m : Bˣ →* Cˣ := Units.map ((algebraMap O C).comp ψ.toRingHom).toMonoidHom
  have e₁ : ∀ i, Θ C (𝟙 _) (F z) (F y' ^ i) (F y') (F x') = d₁ i * m (u₁ i) := fun i =>
    Units.ext (h₁ i ψ _ _ _ _ (hF _) (by rw [← map_pow]; exact hF _) (hF _) (hF _))
  have e₂ : ∀ i, Θ C (𝟙 _) (F z) (F x' ^ i) (F x') (F y') = d₂ i * m (u₂ i) := fun i =>
    Units.ext (h₂ i ψ _ _ _ _ (hF _) (by rw [← map_pow]; exact hF _) (hF _) (hF _))
  have hw := hweil N hN (F x') (F y') (F z) (by rw [← map_pow, hx', map_one]) (by rw [← map_pow, hy', map_one])
    fun a b => by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      exact inOpen_generic P (hF _) ((hin a b).comp _)
  rw [Finset.prod_congr rfl fun i _ => e₁ i, Finset.prod_congr rfl fun i _ => e₂ i, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← map_prod, ← map_prod, mul_div_mul_comm, ← map_div] at hw
  rw [ex, ey, hw]
  rfl
end GlobalTheory.WeilIntegral.Local
