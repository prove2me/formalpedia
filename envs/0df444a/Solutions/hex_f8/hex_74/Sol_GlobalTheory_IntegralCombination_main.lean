-- Prove2me | solution 1 for GlobalTheory.IntegralCombination.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:56.144703+00:00
-- url     : https://prove2.me/submissions/727716fb-210c-468c-b3e6-14b4556a57ac

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPivot
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Theorems.hex_01.hex_9d.Thm_GlobalTheory_IntegralCombination_exists_integral_comb
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IntegralCombination_expandsAt_comb
import Theorems.hex_aa.hex_13.Thm_GlobalTheory_IntegralCombination_sval_eq_zero_of_expandsAt
import Theorems.hex_0f.hex_27.Thm_GlobalTheory_IntegralCombination_exists_eq_smul
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_IntegralCombination_sval_pullAb
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_IntegralCombination_exists_basis
import Theorems.hex_43.hex_54.Thm_GlobalTheory_IntegralCombination_comb_pull
import Theorems.hex_9c.hex_97.Thm_GlobalTheory_IntegralCombination_exists_comb_of_vge
import Theorems.hex_5c.hex_03.Thm_GlobalTheory_FieldBaseChange_secLin_iff
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_9b.hex_f8.Thm_GlobalTheory_PullbackValuation_hom_TF
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_07.hex_f5.Thm_P2M_GlobalTheory_FieldBaseChange_sval_zero__c17798940263
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntegralCombination
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation
namespace GlobalTheory.IntegralCombination
theorem _root_.solution : GlobalFnsSt → TwistBaseChangeStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (k : ℕ), 1 ≤ k → ∀ (σ' : U.SecGF F k) (s : Fam D.toPre F k), U.ExpandsG F k σ' s → (∀ α, VGe D F v k α (s.s α) 0) → ∃ (n : ℕ) (c : Fin n → F) (σ : Fin n → H0 U.LG.L k), (∀ i, (0 : WithTop ℚ) ≤ v (c i)) ∧ GeneratorPullback.SecLin U.LG.L (fun _ : Fin 1 => UnifPre.gFK (G := G) F) (fun _ => (k : ℤ)) σ' (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (k : ℤ)) σ (UnifPre.gFK (G := G) F) (fun i => scal (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left (c i)) := by
  intro _ hT V _ _ _ ϖ hϖ D A G _ _ U F _ _ v hv k hk σ' s ⟨n, c, σ, f, hE, hG, hB⟩ hs
  have hp : UnifPre.gFK (G := G) F ≫ G.hom = (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left ≫
      Spec.map (CommRingCat.ofHom (toF V F)) := by
    have e : (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left ≫ pullback.snd G.hom (jK V) =
        (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left ≫ jFK (R := V) F :=
      (Over.w (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G))).trans
        (Over.w (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G))).symm
    rw [← hom_TF]
    exact (Category.assoc _ _ _).trans ((congrArg _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ jK V) e).trans (Category.assoc _ _ _))))
  have hφ : ∀ _ : Fin 1, UnifPre.gFK (G := G) F = UnifPre.gFK (G := G) F ≫ 𝟙 G.left :=
    fun _ => (Category.comp_id _).symm
  let π := pullOver U.LG.L (fun _ : Fin 1 => (k : ℤ)) hp (φ := fun _ => 𝟙 G.left)
    (φ' := fun _ => UnifPre.gFK (G := G) F) hφ
  have hπ : ∀ (τ : SecG U.toUnifPre k) y J, Good U.LG.L y J →
      sval (π τ) (𝟙 _) y J = sval τ (𝟙 _ ≫ UnifPre.gFK (G := G) F) y J :=
    fun τ y J hJ => sval_pullOver hp hφ τ _ hJ
  choose m b hspan huniq using exists_basis D.toPre F hT hk
  choose w hw using fun p α => hspan α (f p α)
  have hcomb : ∀ (x : Fin n → V) (r : V) (u : (Σ α, Fin (m α)) → V),
      (∀ i : Σ α, Fin (m α), ∑ p, x p * w p i.1 i.2 = r * u i) → ∀ e, U.ExpandsAt e k
        (∑ p, x p • (show SecG U.toUnifPre k from σ p) : SecG U.toUnifPre k)
        (fun α => (r • ∑ i, u ⟨α, i⟩ • b α i : SecAb D.toPre k α)) := fun x r u h e => by
    have H := expandsAt_comb U.toUnifPre e k σ f (fun p => hE p e) x
    refine (congrArg (U.ExpandsAt e k _) (funext fun α => ?_)).mp H
    have hw' : ∀ p, (show SecAb D.toPre k α from f p α) = ∑ i, w p α i • b α i := fun p => hw p α
    show ∑ p, x p • (show SecAb D.toPre k α from f p α) = _
    simp only [hw', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul, h ⟨α, i⟩]
  obtain ⟨l, c', τ, h1, h2⟩ := exists_integral_comb hϖ hv π (fun p (i : Σ α, Fin (m α)) => w p i.1 i.2) σ
    (fun x hx => sec_ext' U.LG.isLB fun y J hJ => by
      rw [hπ _ y J hJ, sval_zero' hJ, ← Category.assoc]
      refine sval_eq_zero_of_expandsAt U hk _ (fun e => ?_) _ y hJ
      simpa only [zero_smul] using hcomb x 0 0 (fun i => by rw [hx, zero_mul]) e)
    (fun x r u hr h => exists_eq_smul hϖ U.toUnifPre k _ _ hr (hcomb x r u h)) c fun ⟨α, i⟩ => by
      obtain ⟨n', a, g, ha, hg⟩ := exists_comb_of_vge (s.s α) (hs α)
      choose w' hw' using fun p => hspan α (g p)
      have e₁ := (secLin_iff (π' := (fst (TF (R := V) F) D.toPre.P.A).left) D.toPre.P.isLB (s.s α) _ _ c
        (fun p => pullAb D.toPre F k α (f p α)) fun p y J hJ => sval_pullAb _ _ _ _ hJ).1 (hB α)
      have e₂ := huniq α _ _ ((comb_pull (fun p => hw p α) c).symm.trans (e₁.symm.trans (hg.trans (comb_pull hw' a))))
      rw [congrFun e₂ i]
      refine v.map_le_sum fun p _ => ?_
      rw [AddValuation.map_mul]
      exact add_nonneg (ha p) (GC.v_alg_nonneg hϖ hv _)
  refine ⟨l, c', τ, h1, (secLin_iff (π' := (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left) U.LG.isLB
    σ' τ _ c' (fun i => π (τ i)) fun i => hπ _).2 ?_⟩
  exact ((secLin_iff (π' := (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left) U.LG.isLB
    σ' σ _ c (fun i => π (σ i)) fun i => hπ _).1 hG).trans h2
end GlobalTheory.IntegralCombination
