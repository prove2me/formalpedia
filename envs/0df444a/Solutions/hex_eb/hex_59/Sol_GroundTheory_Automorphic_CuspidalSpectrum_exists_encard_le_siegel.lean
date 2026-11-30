-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_encard_le_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:35:20.476678+00:00
-- url     : https://prove2.me/submissions/394b3831-9eee-4363-8e74-1353fed0a7b1

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Theorems.hex_a9.hex_2a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_siegel_div_le_mul
import Theorems.hex_e2.hex_4a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_infAt_entry_le
import Theorems.hex_ef.hex_c8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_infAt_conj_le
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_61.hex_5e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_ncard_ratGLBox_le
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_90.hex_19.Thm_GroundTheory_Automorphic_Reduction_prodEquiv_diagUnits_posIdele_snd
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_dd.hex_31.Thm_GroundTheory_Global_norm_algebraMap_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω) {t : ℝ}
    (ht : 0 < t) {Q : Set (normOneGL K n)} (hQ : IsCompact Q) :
    ∃ (C : ℝ) (N : ℕ), ∀ b ∈ ω, ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i),
      (∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) →
      ∀ k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)), ∀ x : normOneGL K n,
      (x : AdelicGLn.AdelicGL K n) = b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * k →
      ∀ R : ℝ, 1 ≤ R → (∀ i j : Fin n, i < j → ρ i / ρ j ≤ R) →
      ∃ m : ℕ, (m : ℝ) ≤ C * R ^ N ∧ ∀ z : normOneGL K n,
        {γ : rationalGLOne K n | γ • z ∈ (fun y => x * y) '' Q}.encard ≤ m := by
  classical
  set Q' : Set (AdelicGLn.AdelicGL K n) :=
    (fun p : AdelicGLn.AdelicGL K n × normOneGL K n × normOneGL K n =>
      p.1 * (p.2.1 : AdelicGLn.AdelicGL K n) * (p.2.2 : AdelicGLn.AdelicGL K n)⁻¹ * p.1⁻¹) ''
      (((maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) : Set (AdelicGLn.AdelicGL K n)) ×ˢ
        (Q ×ˢ Q)) with hQ'_def
  have hQ' : IsCompact Q' := by
    refine (isCompact_maxCompact.prod (hQ.prod hQ)).image ?_
    exact (((continuous_fst.mul (continuous_subtype_val.comp (continuous_fst.comp
      continuous_snd))).mul (continuous_subtype_val.comp (continuous_snd.comp
        continuous_snd)).inv).mul continuous_fst.inv)
  set 𝒦 : Set (FiniteAdeleRing (𝓞 K) K) := ⋃ i : Fin n, ⋃ j : Fin n,
    (fun p : AdelicGLn.AdelicGL K n × AdelicGLn.AdelicGL K n =>
      ((AdelicGLn.prodEquiv K n (p.1 * p.2 * p.1⁻¹)).2 :
        Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) i j) '' (ω ×ˢ Q') with h𝒦_def
  have h𝒦 : IsCompact 𝒦 := by
    refine isCompact_iUnion fun i => isCompact_iUnion fun j => (hω.prod hQ').image ?_
    exact ((continuous_apply j).comp (continuous_apply i)).comp (Units.continuous_val.comp
      (continuous_snd.comp ((AdelicGLn.prodEquiv K n).continuous.comp
        ((continuous_fst.mul continuous_snd).mul continuous_fst.inv))))
  obtain ⟨C₀, N, hC₀⟩ := exists_ncard_ratGLBox_le n h𝒦
  obtain ⟨β₁, hβ₁0, hβ₁⟩ := exists_norm_infAt_entry_le hω
  obtain ⟨β₂, hβ₂0, hβ₂⟩ := exists_norm_infAt_entry_le hQ'
  obtain ⟨β₃, hβ₃0, hβ₃⟩ := exists_norm_infAt_entry_le (hω.image continuous_inv)
  set c := (max 1 t⁻¹) ^ n
  have hc0 : 0 ≤ c := by positivity
  set A := (n : ℝ) ^ 2 * (β₁ * (c * β₂) * β₃)
  have hA : 0 ≤ A := by positivity
  refine ⟨max C₀ 0 * (1 + A) ^ N, N, ?_⟩
  intro b hb ρ hρ hs k hk x hx R hR1 hR
  set a := diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) with ha_def
  set Y : Set (GL (Fin n) K) :=
    {γ | ∃ q ∈ Q', AdelicGLn.diagonal K n γ = b * a * q * a⁻¹ * b⁻¹} with hY_def
  have hT : 0 ≤ A * R := mul_nonneg hA (by linarith)
  have hYbox : Y ⊆ ratGLBox n 𝒦 (A * R) := by
    rintro γ ⟨q, hq, hγ⟩ i j
    refine ⟨?_, fun w => ?_⟩
    · have e1 : algebraMap K (FiniteAdeleRing (𝓞 K) K) ((γ : Matrix (Fin n) (Fin n) K) i j) =
          (((b * a * q * a⁻¹ * b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) i j).2 := by
        rw [← hγ, AdelicGLn.diagonal_apply]
        rfl
      have e2 : (((b * a * q * a⁻¹ * b⁻¹ : AdelicGLn.AdelicGL K n) :
          Matrix (Fin n) (Fin n) 𝔸[K]) i j).2 =
          ((AdelicGLn.prodEquiv K n (b * q * b⁻¹)).2 :
            Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) i j := by
        rw [← AdelicGLn.prodEquiv_apply_snd]
        simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, ha_def,
          prodEquiv_diagUnits_posIdele_snd, mul_one, inv_one]
      rw [e1, e2]
      exact mem_iUnion₂.2 ⟨i, j, (b, q), ⟨hb, hq⟩, rfl⟩
    · have e1 : w ((γ : Matrix (Fin n) (Fin n) K) i j) =
          ‖(infAt w (b * a * q * a⁻¹ * b⁻¹) : Matrix (Fin n) (Fin n) w.Completion) i j‖ := by
        rw [infAt_apply, ← hγ, AdelicGLn.diagonal_apply, ← GroundTheory.Global.norm_algebraMap_apply]
        rfl
      rw [e1]
      have hL : ∀ l m, ρ l / ρ m ≤ c * R := siegel_div_le_mul ht hρ hs hR1 hR
      have h3 : ∀ i j, ‖(((infAt w b)⁻¹ : GL (Fin n) w.Completion) :
          Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ β₃ := fun i j => by
        rw [← infAt_inv]
        exact hβ₃ _ ⟨b, hb, rfl⟩ w i j
      calc ‖(infAt w (b * a * q * a⁻¹ * b⁻¹) : Matrix (Fin n) (Fin n) w.Completion) i j‖
          ≤ (n : ℝ) ^ 2 * (β₁ * (c * R * β₂) * β₃) :=
            norm_infAt_conj_le w b q ρ hρ (hβ₁ b hb w) (hβ₂ q hq w) h3 hL hβ₁0 i j
        _ = A * R := by simp only [A]; ring
  obtain ⟨hfin, hcard⟩ := hC₀ (A * R) hT
  have hYfin : Y.Finite := hfin.subset hYbox
  refine ⟨Y.ncard, ?_, fun z => ?_⟩
  · calc (Y.ncard : ℝ) ≤ ((ratGLBox n 𝒦 (A * R)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hYbox hfin
      _ ≤ C₀ * (1 + A * R) ^ N := hcard
      _ ≤ max C₀ 0 * ((1 + A) * R) ^ N := by
          gcongr
          · exact le_max_left _ _
          · nlinarith
      _ = max C₀ 0 * (1 + A) ^ N * R ^ N := by rw [mul_pow]; ring
  · set S := {γ : rationalGLOne K n | γ • z ∈ (fun y => x * y) '' Q}
    rcases eq_empty_or_nonempty S with h | ⟨γ₀, hγ₀⟩
    · rw [h, encard_empty]
      simp
    have hrat : ∀ δ : rationalGLOne K n, ∃ γ : GL (Fin n) K,
        AdelicGLn.diagonal K n γ = ((δ : normOneGL K n) : AdelicGLn.AdelicGL K n) := fun δ =>
      Subgroup.mem_subgroupOf.1 δ.2
    set f : rationalGLOne K n → GL (Fin n) K := fun δ => Function.invFun (AdelicGLn.diagonal K n)
      (((δ * γ₀⁻¹ : rationalGLOne K n) : normOneGL K n) : AdelicGLn.AdelicGL K n)
    have hf : ∀ δ, AdelicGLn.diagonal K n (f δ) =
        (((δ * γ₀⁻¹ : rationalGLOne K n) : normOneGL K n) : AdelicGLn.AdelicGL K n) := fun δ =>
      Function.invFun_eq (hrat _)
    have hmaps : MapsTo f S Y := by
      intro δ hδ
      obtain ⟨q₁, hq₁, h₁⟩ := hδ
      obtain ⟨q₂, hq₂, h₂⟩ := hγ₀
      have e : ((δ * γ₀⁻¹ : rationalGLOne K n) : normOneGL K n) = x * q₁ * q₂⁻¹ * x⁻¹ := by
        have h₁'' : x * q₁ = (δ : normOneGL K n) * z := h₁
        have h₂'' : x * q₂ = (γ₀ : normOneGL K n) * z := h₂
        have h₁' : (δ : normOneGL K n) = x * q₁ * z⁻¹ := by rw [h₁'', mul_inv_cancel_right]
        have h₂' : (γ₀ : normOneGL K n) = x * q₂ * z⁻¹ := by rw [h₂'', mul_inv_cancel_right]
        rw [Subgroup.coe_mul, Subgroup.coe_inv, h₁', h₂']
        group
      refine ⟨k * (q₁ : AdelicGLn.AdelicGL K n) * (q₂ : AdelicGLn.AdelicGL K n)⁻¹ * k⁻¹,
        ⟨(k, q₁, q₂), ⟨hk, hq₁, hq₂⟩, rfl⟩, ?_⟩
      rw [hf, e]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hx]
      group
    have hinj : InjOn f S := by
      intro δ₁ _ δ₂ _ h
      have := congrArg (AdelicGLn.diagonal K n) h
      rw [hf, hf] at this
      exact mul_right_cancel (Subtype.ext (Subtype.ext this))
    calc S.encard ≤ Y.encard := encard_le_encard_of_injOn hmaps hinj
      _ = Y.ncard := hYfin.cast_ncard_eq.symm
end GroundTheory.Automorphic.CuspidalSpectrum
