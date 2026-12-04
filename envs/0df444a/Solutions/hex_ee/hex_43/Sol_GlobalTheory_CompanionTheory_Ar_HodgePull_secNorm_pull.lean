-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgePull.secNorm_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:29:52.843505+00:00
-- url     : https://prove2.me/submissions/5c26eb7d-6fe0-4786-a837-5748349cb072

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_a2.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductOnSpan
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Theorems.hex_53.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_HodgePull_valAt_pull
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_96.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_zpow
import Theorems.hex_f2.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_exists_chart
import Theorems.hex_b3.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_monomial_pull
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_PairingLevels_Rep_zpow
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgePull
open scoped ComplexOrder Matrix
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X}
  {i : Ω →+* Ω'} {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)} {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}
namespace GlobalTheory.CompanionTheory.Ar.HodgePull
theorem _root_.solution (hd : GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i) (hv : AI.I1.IsBlockMap κ v) (hy : ∀ q, y' (v q) = i (y q))
    {L : HermLine J} {L' : HermLine J'} (hP : AI.I4.IsPullHerm κ v L L') {e₀ : Ω} {z : Sp ℂ ⟶ X'}
    (hq : genPt ξ' ⤳ centre z) {w : (Σ k, J' k) → ℂ} (hw : CoordsAt ξ' y' z w) {τ : Ω} {nn : ℝ}
    (h : SecNorm ξ y L e₀ (z ≫ f) (fun p => w (v p)) τ nn) {c : Ω'} {u : ℂ} (hu : ValAt ξ' z c u) (hu0 : u ≠ 0)
    (n : ℤ) : SecNorm ξ' y' L' (i e₀) z w (c ^ n * i τ) (‖u‖ ^ n * nn) := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨(map_ne_zero i).2 he, hw, fun c' hc' => ?_⟩
  obtain ⟨d, hdv⟩ := FlagPull.exists_chart hv c'
  have hdn : ∀ k, (fun p => w (v p)) ⟨k, d k⟩ ≠ 0 := fun k => by
    show w (v ⟨k, d k⟩) ≠ 0
    rw [hdv k]
    exact hc' _
  obtain ⟨u₁, h1, h2⟩ := hs d hdn
  have h2' : nn * L.h (fun p => w (v p)) = ‖u₁‖ * ∏ k, ‖w (v ⟨k, d k⟩)‖ ^ L.a k := h2
  have h3 := valAt_pull hd hq h1
  refine ⟨u ^ n * u₁, ?_, ?_⟩
  · have e : c ^ n * i τ / ((∏ k', y' ⟨k', c' k'⟩ ^ L'.a k') * i e₀) =
        c ^ n * i (τ / ((∏ k, y ⟨k, d k⟩ ^ L.a k) * e₀)) := by
      rw [hP.1, FlagPull.monomial_pull hv hy L.a hdv, map_div₀, map_mul, mul_div_assoc]
    rw [e]
    exact CxVal.mul (CxVal.zpow hu hu0 n) h3
  · have e1 : ∏ k', ‖w ⟨k', c' k'⟩‖ ^ L'.a k' = ∏ k, ‖w (v ⟨k, d k⟩)‖ ^ L.a k := by
      rw [hP.1]
      exact FlagPull.monomial_pull (i := RingHom.id ℝ) (y := fun p => ‖w (v p)‖) (y' := fun p => ‖w p‖) hv
        (fun _ => rfl) L.a hdv
    rw [hP.2 w, e1, norm_mul, norm_zpow, _root_.mul_assoc, h2', _root_.mul_assoc]
end GlobalTheory.CompanionTheory.Ar.HodgePull
