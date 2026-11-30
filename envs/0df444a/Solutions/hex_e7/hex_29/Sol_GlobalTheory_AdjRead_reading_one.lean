-- Prove2me | solution 1 for GlobalTheory.AdjRead.reading_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:37:41.515724+00:00
-- url     : https://prove2.me/submissions/474eee80-b520-4dd9-b437-aa71bf819747

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_4a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBaseStatement
import Definitions.hex_9f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AbelianHolomorphicFrameReadingConstOfFormsCancelStatement
import Definitions.hex_7f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingCorrMulInvStatement
import Definitions.hex_9b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingPullbackPeriodRigidStatement
import Definitions.hex_3b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjReadingOne
import Theorems.hex_af.hex_39.Thm_P2M_GlobalTheory_AdjRead_comp_ad__1f5d75380be3
import Theorems.hex_e6.hex_d0.Thm_P2M_GlobalTheory_AdjRead_one_ad__554dde3ddb02
import Theorems.hex_a0.hex_05.Thm_GlobalTheory_AdjRead_exists_norm
import Theorems.hex_58.hex_eb.Thm_GlobalTheory_AdjRead_e_zero
import Theorems.hex_68.hex_31.Thm_GlobalTheory_AdjRead_psumL_apply
import Theorems.hex_e4.hex_12.Thm_GlobalTheory_AdjRead_cub_e
import Theorems.hex_ad.hex_ee.Thm_GlobalTheory_AdjRead_sum_herm
import Theorems.hex_8c.hex_d4.Thm_GlobalTheory_AdjRead_hol_comp
import Theorems.hex_be.hex_a6.Thm_GlobalTheory_AdjRead_span_prod
import Theorems.hex_73.hex_3a.Thm_GlobalTheory_T_abelianHolomorphicFrame_reading_const_of_forms_cancel
import Theorems.hex_07.hex_2b.Thm_GlobalTheory_T_generatorReading_corr_mul_inv
import Theorems.hex_7f.hex_89.Thm_GlobalTheory_T_generatorReading_pullback_period_rigid
import Theorems.hex_2f.hex_24.Thm_GlobalTheory_T_isHolFam_pullback_lift_of_common_base
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AdjRead
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
variable {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)
private theorem genRd_of_specComplex {Z : Scheme.{0}} (q : Sp ℂ ⟶ Z) :
    Φ.GenRd (K := PEmpty) PEmpty.elim PEmpty.elim (LB.oneGen L.L) q PEmpty.elim 1 := by
  refine ⟨fun k => k.elim, fun j hU => ?_⟩
  simp [LB.oneGen, valAt', hU, valAt]
  erw [map_one, map_one]
private theorem sameSum_adφ_adε_empty (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'] :
    LB.SameSum (fun k => (lift (1 : A ⊗ A ⟶ A) (1 : A ⊗ A ⟶ A)).left ≫ adφ f f' k) adε
      (PEmpty.elim : PEmpty → ((A ⊗ A).left ⟶ A.left)) PEmpty.elim := by
  unfold LB.SameSum
  intro ψ
  have hk : ∀ k, (lift (1 : A ⊗ A ⟶ A) (1 : A ⊗ A ⟶ A)).left ≫ adφ f f' k = (1 : A ⊗ A ⟶ A).left :=
    fun k => one_adφ f f' k
  have hs : ∑ k, adε k = 0 := by simp [adε, Fintype.sum_sum_type]
  have e1 : ∀ k, ((lift (1 : A ⊗ A ⟶ A) (1 : A ⊗ A ⟶ A)).left ≫ adφ f f' k = ψ) ↔
      ((1 : A ⊗ A ⟶ A).left = ψ) := fun k => by rw [hk k]
  by_cases hψ : (1 : A ⊗ A ⟶ A).left = ψ
  · rw [Finset.sum_congr rfl (fun k _ => if_pos ((e1 k).mpr hψ)), hs]
    simp
  · rw [Finset.sum_congr rfl (fun k _ => if_neg (fun h => hψ ((e1 k).mp h)))]
    simp
end GlobalTheory.AdjRead
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdjRead
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
variable {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)
namespace GlobalTheory.AdjRead
theorem _root_.solution (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f']
    (H : LBIso (cubeLB A ![fst A A ≫ f, snd A A] L.L) (cubeLB A ![fst A A, snd A A ≫ f'] L.L))
    (α β : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hα : ∀ z, Φ.e (α z) = Φ.e z ≫ f) (hβ : ∀ z, Φ.e (β z) = Φ.e z ≫ f')
    (h₁ : ∀ z w, hermForm Φ.Hm (α z) w = hermForm Φ.Hm z (β w))
    (h₂ : ∀ z w, hermForm Φ.Hm (β z) w = hermForm Φ.Hm z (α w)) :
    ∃ u : LB.Gen (LB.LinComb L.L (adφ f f') adε), u.IsGen ∧ ∀ z w : Fin g → ℂ,
      Φ.GenRd _ _ u (lift (Φ.e z) (Φ.e w)).left
        (Sum.elim (fun I => psumL 2 g I ![z, β w]) (fun I => psumL 2 g I ![α z, w])) 1 := by
  obtain ⟨u, hu, hn⟩ := exists_norm L.isLB f f' H
  let C : (Fin (g + g) → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) × (Fin g → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv ≪≫ₗ LinearEquiv.sumArrowLequivProdArrow (Fin g) (Fin g) ℂ ℂ
  let M1 : (Fin g → ℂ) × (Fin g → ℂ) →ₗ[ℂ] (Fin 2 → Fin g → ℂ) :=
    LinearMap.pi ![LinearMap.fst ℂ _ _, β ∘ₗ LinearMap.snd ℂ _ _]
  let M2 : (Fin g → ℂ) × (Fin g → ℂ) →ₗ[ℂ] (Fin 2 → Fin g → ℂ) :=
    LinearMap.pi ![α ∘ₗ LinearMap.fst ℂ _ _, LinearMap.snd ℂ _ _]
  have hM1 : ∀ a b, M1 (a, b) = ![a, β b] := by intro a b; funext i; fin_cases i <;> rfl
  have hM2 : ∀ a b, M2 (a, b) = ![α a, b] := by intro a b; funext i; fin_cases i <;> rfl
  let Λ : (ULift.{0} (Finset (Fin 2)) ⊕ ULift.{0} (Finset (Fin 2))) → (Fin (g + g) → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
    Sum.elim (fun I => psumL 2 g I ∘ₗ M1 ∘ₗ C.toLinearMap) (fun I => psumL 2 g I ∘ₗ M2 ∘ₗ C.toLinearMap)
  let q : (Fin (g + g) → ℂ) → (Sp ℂ ⟶ (A ⊗ A).left) := fun v => (lift (Φ.e (C v).1) (Φ.e (C v).2)).left
  have hlat : ∀ a ∈ Φ.lat, β a ∈ Φ.lat ∧ α a ∈ Φ.lat := by
    intro a ha
    have h1 : Φ.e a = 1 := (Φ.e_ker a).mpr ha
    refine ⟨(Φ.e_ker _).mp ?_, (Φ.e_ker _).mp ?_⟩
    · rw [hβ, h1]; simp
    · rw [hα, h1]; simp
  have hq : IsHolFam q := by
    have h1 := hol_comp Φ ((LinearMap.fst ℂ _ _) ∘ₗ C.toLinearMap)
    have h2 := hol_comp Φ ((LinearMap.snd ℂ _ _) ∘ₗ C.toLinearMap)
    exact GlobalTheory.T.isHolFam_pullback_lift_of_common_base S A.left A.left A.hom A.hom (g + g) _ _ x0 (fun _ => Over.w _) (fun _ => Over.w _) h1 h2
  have hφ : ∀ z k, q z ≫ adφ f f' k = (Φ.e (Λ k z)).left := by
    intro z k
    simp only [q]
    rw [comp_adφ]
    rcases k with I | I
    · simp only [Sum.elim_inl, Λ, LinearMap.comp_apply]
      rw [← hβ]
      have hx : (![Φ.e (C z).1, Φ.e (β (C z).2)] : Fin 2 → (Over.mk x0 ⟶ A)) =
          fun i => Φ.e (![(C z).1, β (C z).2] i) := by
        funext i; fin_cases i <;> rfl
      rw [hx, cub_e]
      congr 3
      exact (hM1 (C z).1 (C z).2).symm
    · simp only [Sum.elim_inr, Λ, LinearMap.comp_apply]
      rw [← hα]
      have hx : (![Φ.e (α (C z).1), Φ.e (C z).2] : Fin 2 → (Over.mk x0 ⟶ A)) =
          fun i => Φ.e (![α (C z).1, (C z).2] i) := by
        funext i; fin_cases i <;> rfl
      rw [hx, cub_e]
      congr 3
      exact (hM2 (C z).1 (C z).2).symm
  have hper : ∀ gm ∈ ((Φ.lat.prod Φ.lat).comap C.toAddEquiv.toAddMonoidHom : AddSubgroup (Fin (g + g) → ℂ)),
      (∀ z, q (z + gm) = q z) ∧ ∀ k, Λ k gm ∈ Φ.lat := by
    intro gm hgm
    have hg : (C gm).1 ∈ Φ.lat ∧ (C gm).2 ∈ Φ.lat := AddSubgroup.mem_prod.mp (AddSubgroup.mem_comap.mp hgm)
    refine ⟨fun z => ?_, fun k => ?_⟩
    · simp only [q, map_add, Prod.fst_add, Prod.snd_add, Φ.e_add, (Φ.e_ker _).mpr hg.1, (Φ.e_ker _).mpr hg.2]
      rw [_root_.mul_one, _root_.mul_one]
    · rcases k with I | I
      · show psumL 2 g I (M1 (C gm)) ∈ Φ.lat
        rw [psumL_apply]
        refine AddSubgroup.sum_mem _ (fun i _ => ?_)
        fin_cases i
        · exact hg.1
        · exact (hlat _ hg.2).1
      · show psumL 2 g I (M2 (C gm)) ∈ Φ.lat
        rw [psumL_apply]
        refine AddSubgroup.sum_mem _ (fun i _ => ?_)
        fin_cases i
        · exact (hlat _ hg.1).2
        · exact hg.2
  have hherm : ∀ z w, ∑ k, (adε k : ℂ) * hermForm Φ.Hm (Λ k z) (Λ k w) = 0 := by
    intro z w
    rw [Fintype.sum_sum_type]
    simp only [adε, Λ, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [sum_herm, sum_herm]
    simp [M1, M2, h₁, h₂]
  obtain ⟨⟨v, hv0, hv⟩, -⟩ := GlobalTheory.T.abelianHolomorphicFrame_reading_const_of_forms_cancel S A L x0 g Φ (A ⊗ A).left _ (adφ f f') adε u hu (g + g) q Λ _ hq hφ
    (span_prod C Φ.lat Φ.span) hper hherm
  have hv1 : v = 1 := by
    have h0 := hv 0
    have hq0 : q 0 ≫ (lift (1 : A ⊗ A ⟶ A) (1 : A ⊗ A ⟶ A)).left = q 0 := by
      have he : Φ.e (C 0).1 = 1 ∧ Φ.e (C 0).2 = 1 := by simp [e_zero]
      simp only [q, he.1, he.2]
      rw [← Over.comp_left, comp_lift]
      simp only [MonObj.comp_one]
    rw [← hq0] at h0
    have hp := ((GlobalTheory.T.generatorReading_pullback_period_rigid S A L x0 g Φ (A ⊗ A).left _ (adφ f f') adε u).1 (A ⊗ A).left
      (lift (1 : A ⊗ A ⟶ A) (1 : A ⊗ A ⟶ A)).left (q 0) _ v).mpr h0
    have hone := genRd_of_specComplex Φ (q 0)
    have hsame := sameSum_adφ_adε_empty f f'
    exact (GlobalTheory.T.generatorReading_corr_mul_inv S A L x0 g Φ (A ⊗ A).left _ PEmpty _ adε PEmpty.elim PEmpty.elim _ (LB.oneGen L.L) (q 0) _
      PEmpty.elim v 1 hp hone).2.1 hn hsame ⟨fun _ => 0, fun k => by simp [Λ], fun k => k.elim⟩
  subst hv1
  refine ⟨u, hu, fun z w => ?_⟩
  have h := hv (C.symm (z, w))
  have hq' : q (C.symm (z, w)) = (lift (Φ.e z) (Φ.e w)).left := by simp [q]
  have hΛ : (fun k => Λ k (C.symm (z, w))) =
      Sum.elim (fun I => psumL 2 g I ![z, β w]) (fun I => psumL 2 g I ![α z, w]) := by
    funext k
    rcases k with I | I
    · show psumL 2 g I (M1 (C (C.symm (z, w)))) = _
      rw [LinearEquiv.apply_symm_apply, hM1]
      rfl
    · show psumL 2 g I (M2 (C (C.symm (z, w)))) = _
      rw [LinearEquiv.apply_symm_apply, hM2]
      rfl
  rw [hq', hΛ] at h
  exact h
end GlobalTheory.AdjRead
