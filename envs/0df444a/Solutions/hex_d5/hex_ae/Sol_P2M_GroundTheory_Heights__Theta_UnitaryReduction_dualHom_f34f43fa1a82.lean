-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_UnitaryReduction_dualHom_f34f43fa1a82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:18.084255+00:00
-- url     : https://prove2.me/submissions/58804c1a-d42b-431a-805c-097030360354

import Mathlib
import Definitions.hex_ff.hex_54.Def_GroundTheory_HeightsAndTheta_Theta_UnitaryReduction_UnipotentRadicalPlaces
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
import Theorems.hex_e8.hex_d4.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_sum_re_embedding_cacaade79f36
import Theorems.hex_32.hex_5f.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_mem_two_invDiff_iff_7e97d9b4234b
import Theorems.hex_07.hex_da.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_exists_of_integral_pairing_1695ad4223e0
import Theorems.hex_c1.hex_cb.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_exists_dualBasis_51edd028661f
import Theorems.hex_ce.hex_ce.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_smul__159faebf7988
import Theorems.hex_80.hex_08.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_sum_smul__cca5697fea3e
import Theorems.hex_13.hex_f2.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_ext_pt_6623cc5f58f5
import Theorems.hex_e1.hex_f9.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_fibMap_pt__4ddfecfe2e3e
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_fibMap_mem_fibSub_8b8ba506aff5
import Theorems.hex_cf.hex_ee.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_fibFun_pt_a0a904ee7637
import Theorems.hex_d7.hex_da.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_dualBasis_at_0be4444c405d
import Theorems.hex_f8.hex_18.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_re_trace_comp_adjoint_67c90ea6f5af
import Theorems.hex_16.hex_b1.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_adjoint_maps_25278240734b
import Theorems.hex_f7.hex_6c.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_map_smulIdeal_mem_8e11f8c73c62
import Theorems.hex_37.hex_82.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_form_mem_of_smulIdeal_c736a6e4c699
import Theorems.hex_4d.hex_6b.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_mem_espan_of_smulIdeal_163fc46a0350
import Theorems.hex_4d.hex_53.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_map_espan_mem_a2a74925b0cf
import Theorems.hex_cc.hex_fa.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_fibMap_fibSub_0741dd921c5a
import Theorems.hex_be.hex_eb.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_eqOn_fibSub_e5866ef00b00
import Theorems.hex_77.hex_00.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_mem_fibSub_fd4126231792
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.UnitaryReduction
open NumberField Module FunctionalEquationAlt FunctionalEquationAlt.MetSpace DualHomPf
open scoped InnerProductSpace nonZeroDivisors
namespace GroundTheory.Heights₂.Theta.UnitaryReduction
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E]
    [IsTotallyComplex E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    DualHom.Statement F E := by
  intro S S' A B' hA hB'
  obtain ⟨nb, b, ρ, hbB, hρO, hidB⟩ := exists_dualBasis B' hB'
  ext T
  constructor
  · rintro ⟨hTS, hTZ⟩
    obtain ⟨na, a, σ, haA, hσO, hidA⟩ := exists_dualBasis A hA
    have hwB : ∀ τ, ∀ y ∈ (S'.fibSub (espan B') τ)ᗮ, LinearMap.adjoint (T τ) y = 0 :=
      fun τ => (adjoint_maps (T τ) _ _ (hTS τ).1 (hTS τ).2).1
    have hwA : ∀ τ y, LinearMap.adjoint (T τ) y ∈ S.fibSub (espan A) τ :=
      fun τ => (adjoint_maps (T τ) _ _ (hTS τ).1 (hTS τ).2).2
    have hint : ∀ (i : Fin na) (j : Fin nb) (c : 𝓞 E), ∃ n : ℤ, ∑ τ : InfinitePlace E,
        (τ.embedding (c : E) *
          (fun τ : InfinitePlace E => fibFun S τ (σ i) (LinearMap.adjoint (T τ) (S'.pt τ (b j)))) τ).re
          = n := by
      intro i j c
      let U' : S.V →ₗ[E] S'.V := ((c : E) • σ i).smulRight (b j)
      have hU'v : ∀ v, U' v = ((c : E) * σ i v) • b j := fun v => by
        simp only [U', LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
      let γ : ∀ τ : InfinitePlace E, S.FibSp τ →ₗ[ℂ] S'.FibSp τ := fun τ =>
        S.fibMap S' U' τ ∘ₗ ((S.fibSub (espan A) τ).starProjection : S.FibSp τ →ₗ[ℂ] S.FibSp τ)
      have hγ : γ ∈ homImage A B' := by
        refine ⟨fun τ => ⟨fun y hy => ?_, fun y => ?_⟩, U', fun x hx => ?_, fun τ x hx => ?_⟩
        · simp only [γ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
            (Submodule.starProjection_apply_eq_zero_iff _).mpr hy, map_zero]
        · exact fibMap_mem_fibSub S τ S' U' (espan B') (fun v => by
            rw [hU'v]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hbB j))) _
        · obtain ⟨o, ho⟩ := hσO i x hx
          rw [hU'v, ← ho, RingOfIntegers.coe_eq_algebraMap, ← map_mul, algebraMap_smul]
          exact Submodule.smul_mem _ _ (hbB j)
        · have hpt := pt_mem_fibSub S τ (espan A) (Submodule.subset_span hx : x ∈ espan A)
          simp only [γ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
            Submodule.starProjection_eq_self_iff.mpr hpt]
          rfl
      obtain ⟨n, hn⟩ := hTZ γ hγ
      refine ⟨n, ?_⟩
      rw [← hn]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hU' : S.fibMap S' U' τ =
          ((τ.embedding (c : E)) • fibFun S τ (σ i)).smulRight (S'.pt τ (b j)) := by
        refine ext_pt S τ fun v => ?_
        rw [fibMap_pt', hU'v, pt_smul', LinearMap.smulRight_apply, LinearMap.smul_apply, fibFun_pt,
          map_mul, smul_eq_mul]
      have hcomp : γ τ ∘ₗ LinearMap.adjoint (T τ) =
          ((τ.embedding (c : E)) • (fibFun S τ (σ i) ∘ₗ LinearMap.adjoint (T τ))).smulRight
            (S'.pt τ (b j)) := by
        refine LinearMap.ext fun y => ?_
        have hy := hwA τ y
        simp only [γ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          Submodule.starProjection_eq_self_iff.mpr hy, hU', LinearMap.smulRight_apply,
          LinearMap.smul_apply]
      change (τ.embedding (c : E) * fibFun S τ (σ i) (LinearMap.adjoint (T τ) (S'.pt τ (b j)))).re =
        hsInner S (T τ) (γ τ)
      unfold hsInner
      rw [re_trace_comp_adjoint (T τ) (γ τ), hcomp, LinearMap.trace_smulRight,
        LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    choose t ht using fun i j => exists_of_integral_pairing _ (hint i j)
    let U : S'.V →ₗ[E] S.V := ∑ j, (ρ j).smulRight (∑ i, t i j • a i)
    have hUv : ∀ v, U v = ∑ j, ρ j v • ∑ i, t i j • a i := fun v => by
      simp only [U, LinearMap.sum_apply, LinearMap.smulRight_apply]
    refine ⟨U, fun y hy => ?_, fun τ => ?_⟩
    · rw [hUv]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Finset.smul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_smul]
      refine Submodule.subset_span ⟨ρ j y * t i j, ?_, a i, haA i, rfl⟩
      obtain ⟨o, ho⟩ := hρO j y hy
      rw [← ho, ← Algebra.smul_def]
      exact Submodule.smul_mem (_ : Submodule (𝓞 E) E) o (ht i j).2
    · have hUfib : S'.fibMap S U τ =
          ∑ j, (fibFun S' τ (ρ j)).smulRight (S.pt τ (∑ i, t i j • a i)) := by
        refine ext_pt S' τ fun v => ?_
        rw [fibMap_pt', hUv, pt_sum_smul', LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smulRight_apply, fibFun_pt]
      have hwU : LinearMap.adjoint (T τ) = S'.fibMap S U τ ∘ₗ
          ((S'.fibSub (espan B') τ).starProjection : S'.FibSp τ →ₗ[ℂ] S'.FibSp τ) := by
        refine LinearMap.ext fun y => ?_
        have hperp := (S'.fibSub (espan B') τ).sub_starProjection_mem_orthogonal y
        have hPB := (S'.fibSub (espan B') τ).starProjection_apply_mem y
        have hsplit : y = (S'.fibSub (espan B') τ).starProjection y +
            (y - (S'.fibSub (espan B') τ).starProjection y) := by abel
        rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        conv_lhs => rw [hsplit, map_add, hwB τ _ hperp, add_zero]
        generalize (S'.fibSub (espan B') τ).starProjection y = x at hPB ⊢
        have hx := dualBasis_at S' τ B' b ρ hidB hPB
        conv_lhs => rw [hx]
        rw [map_sum, hUfib, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, LinearMap.smulRight_apply]
        congr 1
        have hA' := dualBasis_at S τ A a σ hidA (hwA τ (S'.pt τ (b j)))
        rw [hA', pt_sum_smul']
        exact Finset.sum_congr rfl fun i _ => by rw [(ht i j).1 τ]
      rw [← hwU, LinearMap.adjoint_adjoint]
  · rintro ⟨U, hU, hT⟩
    have hUE : ∀ y ∈ espan B', U y ∈ espan A := fun y hy =>
      map_espan_mem B' A U (fun x hx => mem_espan_of_smulIdeal _ A (hU x hx)) hy
    have hX : ∀ τ, (∀ y ∈ (S'.fibSub (espan B') τ)ᗮ, (S'.fibMap S U τ ∘ₗ
        ((S'.fibSub (espan B') τ).starProjection : S'.FibSp τ →ₗ[ℂ] S'.FibSp τ)) y = 0) ∧
        ∀ y, (S'.fibMap S U τ ∘ₗ
          ((S'.fibSub (espan B') τ).starProjection : S'.FibSp τ →ₗ[ℂ] S'.FibSp τ)) y ∈
            S.fibSub (espan A) τ := by
      intro τ
      refine ⟨fun y hy => ?_, fun y => ?_⟩
      · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          (Submodule.starProjection_apply_eq_zero_iff _).mpr hy, map_zero]
      · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        exact fibMap_fibSub S' S τ U (espan B') (espan A) hUE
          ((S'.fibSub (espan B') τ).starProjection_apply_mem y)
    refine ⟨fun τ => ?_, fun γ hγ => ?_⟩
    · rw [hT τ]
      exact adjoint_maps _ _ _ (hX τ).1 (hX τ).2
    · obtain ⟨_, U', hU'A, hγpt⟩ := hγ
      let t : E := ∑ j, ρ j (U' (U (b j)))
      have ht : t ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (2 : E) * invDiff E := by
        refine Submodule.sum_mem (_ : Submodule (𝓞 E) E) fun j _ => ?_
        exact form_mem_of_smulIdeal _ B' (ρ j) (hρO j)
          (map_smulIdeal_mem _ A B' U' hU'A (hU (b j) (hbB j)))
      obtain ⟨n, hn⟩ := (mem_two_invDiff_iff t).mp ht 1
      refine ⟨n, ?_⟩
      have hU'E : ∀ y ∈ espan A, U' y ∈ espan B' := fun y hy =>
        map_espan_mem A B' U' (fun x hx => Submodule.subset_span (hU'A x hx)) hy
      have hτ : ∀ τ : InfinitePlace E, hsInner S (T τ) (γ τ) = (τ.embedding t).re := by
        intro τ
        unfold hsInner
        rw [re_trace_comp_adjoint, hT τ, LinearMap.adjoint_adjoint]
        have hγU : ∀ x ∈ S.fibSub (espan A) τ, γ τ x = S.fibMap S' U' τ x := fun x hx =>
          eqOn_fibSub S τ A (fun a ha => by rw [hγpt τ a ha, fibMap_pt']) hx
        have hcomp : γ τ ∘ₗ (S'.fibMap S U τ ∘ₗ
            ((S'.fibSub (espan B') τ).starProjection : S'.FibSp τ →ₗ[ℂ] S'.FibSp τ)) =
            ∑ j, ((fibFun S' τ (ρ j)) ∘ₗ
              ((S'.fibSub (espan B') τ).starProjection : S'.FibSp τ →ₗ[ℂ] S'.FibSp τ)).smulRight
                (S'.pt τ (U' (U (b j)))) := by
          refine LinearMap.ext fun y => ?_
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.sum_apply,
            LinearMap.smulRight_apply]
          have hPB := (S'.fibSub (espan B') τ).starProjection_apply_mem y
          generalize (S'.fibSub (espan B') τ).starProjection y = x at hPB ⊢
          have hx := dualBasis_at S' τ B' b ρ hidB hPB
          conv_lhs => rw [hx]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, map_smul, fibMap_pt',
            hγU _ (pt_mem_fibSub S τ (espan A) (hUE _ (Submodule.subset_span (hbB j)))),
            fibMap_pt']
        have hterm : ∀ j, LinearMap.trace ℂ (S'.FibSp τ) (((fibFun S' τ (ρ j)) ∘ₗ
            ((S'.fibSub (espan B') τ).starProjection : S'.FibSp τ →ₗ[ℂ] S'.FibSp τ)).smulRight
              (S'.pt τ (U' (U (b j))))) = τ.embedding (ρ j (U' (U (b j)))) := by
          intro j
          rw [LinearMap.trace_smulRight, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
            Submodule.starProjection_eq_self_iff.mpr (pt_mem_fibSub S' τ (espan B')
              (hU'E _ (hUE _ (Submodule.subset_span (hbB j))))), fibFun_pt]
        rw [hcomp, map_sum, Finset.sum_congr rfl fun j _ => hterm j, ← map_sum]
      unfold eucl
      rw [Finset.sum_congr rfl fun τ _ => hτ τ, sum_re_embedding]
      have hn' : Algebra.trace ℚ E t = 2 * n := by simpa using hn
      rw [hn']
      push_cast
      ring
end GroundTheory.Heights₂.Theta.UnitaryReduction
