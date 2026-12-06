-- Prove2me | solution 1 for GlobalTheory.St.G.FirstColumn.columns_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:43:36.261985+00:00
-- url     : https://prove2.me/submissions/56b3534d-8a04-48d4-8380-ec557fdec909

import Mathlib
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_16.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstColumn
variable {K A : Type} [Field K] [CommRing A] {n : ℕ}
namespace GlobalTheory.St.G.FirstColumn
theorem _root_.solution (sp : A ≃+* K × K) (I : Subring A) (Λ : Submodule I (Fin n → A)) (O : Subring K) (g : ℕ)
    (hint : ∀ x, x ∈ I ↔ (sp x).1 ∈ O ∧ (sp x).2 ∈ O)
    (hΛ : ∀ y : Fin n → A, y ∈ Λ ↔ (∃ y₁ ∈ Λ, ∀ b, (sp (y₁ b)).1 = (sp (y b)).1) ∧
      ∃ y₂ ∈ Λ, ∀ b, (sp (y₂ b)).2 = (sp (y b)).2)
    (c : Fin n → Fin n → A) (hc : ∀ j, c j ∈ Λ) (hc2 : ∀ j a, (sp (c j a)).2 = 0)
    (fr fri : Matrix (Fin n) (Fin n) K) (hinv : fri * fr = 1) (hinv' : fr * fri = 1)
    (hfr0 : fr = Matrix.of (fun a j => (sp (c j a)).1))
    (hfr : ∀ x : Fin n → K, (∃ y ∈ Λ, ∀ a, (sp (y a)).1 = x a) ↔ ∀ a, (fri *ᵥ x) a ∈ O)
    (y : Matrix (Fin n) (Fin n) A) (hy : ∀ x ∈ Λ, y *ᵥ x ∈ Λ) :
    (∀ a b, (fri * y.map ((RingHom.fst K K).comp sp.toRingHom) * fr) a b ∈ O) ∧
    ((∀ i : Fin n, InModL Λ g (c '' {j | j.1 < i.1}) ((y - 1) *ᵥ c i)) ↔
      ∀ a b : Fin n, b ≤ a → ∃ w ∈ O,
        (fri * y.map ((RingHom.fst K K).comp sp.toRingHom) * fr) a b - (if a = b then 1 else 0) = (g : K) * w) := by
  set φ : A →+* K := (RingHom.fst K K).comp sp.toRingHom with hφ
  set ψ : A →+* K := (RingHom.snd K K).comp sp.toRingHom with hψ
  have hφa : ∀ x, φ x = (sp x).1 := fun _ => rfl
  have hψa : ∀ x, ψ x = (sp x).2 := fun _ => rfl
  set M := fri * y.map φ * fr with hM

  have hcol : ∀ j, (φ ∘ c j) = fr *ᵥ Pi.single j 1 := by
    intro j
    funext a
    rw [Matrix.mulVec_single_one, hfr0]
    rfl
  have hgen : ∀ (Z : Matrix (Fin n) (Fin n) A) (i : Fin n),
      fri *ᵥ (φ ∘ (Z *ᵥ c i)) = fun a => (fri * Z.map φ * fr) a i := by
    intro Z i
    have h1 : φ ∘ (Z *ᵥ c i) = Z.map φ *ᵥ (fr *ᵥ Pi.single i 1) := by
      funext a
      rw [← hcol i]
      exact RingHom.map_mulVec φ Z (c i) a
    rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  have hbasis : ∀ j, fri *ᵥ (φ ∘ c j) = Pi.single j 1 := by
    intro j
    rw [hcol j, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hmap1 : (y - 1).map φ = y.map φ - 1 := by
    ext a b
    simp [Matrix.one_apply, apply_ite φ]
  have hD : ∀ i, fri *ᵥ (φ ∘ ((y - 1) *ᵥ c i)) = fun a => M a i - if a = i then 1 else 0 := by
    intro i
    rw [hgen, hmap1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv]
    funext a
    simp [Matrix.sub_apply, Matrix.one_apply, hM]
  have hMO : ∀ a b, M a b ∈ O := by
    intro a b
    have h := (hfr (φ ∘ (y *ᵥ c b))).1 ⟨y *ᵥ c b, hy _ (hc b), fun _ => rfl⟩ a
    rw [hgen] at h
    exact h
  refine ⟨hMO, ?_, ?_⟩
  · intro h a b hba
    have hspan : ∀ s ∈ Submodule.span I (c '' {j | j.1 < b.1}), (fri *ᵥ (φ ∘ s)) a = 0 := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        rw [hbasis j]
        have : a ≠ j := by
          intro h'
          subst h'
          exact absurd hba (not_le.2 hj)
        simp [Pi.single_apply, this]
      | zero =>
        have : (φ ∘ (0 : Fin n → A)) = 0 := by funext; simp
        rw [this]
        simp
      | add x x' _ _ hx hx' =>
        have : (φ ∘ (x + x')) = φ ∘ x + φ ∘ x' := by funext; simp
        rw [this, Matrix.mulVec_add, Pi.add_apply, hx, hx', add_zero]
      | smul r x _ hx =>
        have : (φ ∘ (r • x)) = φ (r : A) • (φ ∘ x) := by
          funext b
          simp [Subring.smul_def]
        rw [this, Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]
    obtain ⟨s, hs, z, hz, e⟩ := h b
    have hs0 := hspan s hs
    refine ⟨(fri *ᵥ (φ ∘ z)) a, (hfr _).1 ⟨z, hz, fun _ => rfl⟩ a, ?_⟩
    have h1 : φ ∘ ((y - 1) *ᵥ c b) = φ ∘ s + (g : K) • (φ ∘ z) := by
      rw [e]
      funext b
      simp
    have h2 := congrFun (hD b) a
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, hs0, zero_add] at h2
    simpa using h2.symm
  · intro h i
    have h' : ∀ a : Fin n, ∃ w ∈ O, (i ≤ a → M a i - (if a = i then 1 else 0) = (g : K) * w) ∧ (a < i → w = 0) := by
      intro a
      by_cases hia : i ≤ a
      · obtain ⟨w, hw, e⟩ := h a i hia
        exact ⟨w, hw, fun _ => e, fun h'' => absurd h'' (not_lt.2 hia)⟩
      · exact ⟨0, O.zero_mem, fun h'' => absurd h'' hia, fun _ => rfl⟩
    choose W hWO hW hW0 using h'
    have hri : ∀ j, sp.symm (M j i, 0) ∈ I := by
      intro j
      rw [hint]
      simp only [RingEquiv.apply_symm_apply]
      exact ⟨hMO j i, O.zero_mem⟩
    have hz0 : ∀ a, ψ (sp.symm ((fr *ᵥ W) a, 0)) = 0 := by
      intro a
      simp [hψa]
    set z : Fin n → A := fun a => sp.symm ((fr *ᵥ W) a, 0) with hz
    have hzΛ : z ∈ Λ := by
      rw [hΛ]
      refine ⟨?_, 0, Λ.zero_mem, fun b => ?_⟩
      · obtain ⟨y₁, hy₁, e⟩ := (hfr (fr *ᵥ W)).2 (fun a => by
          rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
          exact hWO a)
        exact ⟨y₁, hy₁, fun b => by rw [e b]; simp [hz]⟩
      · simp [hz]
    set s : Fin n → A := ∑ j ∈ Finset.univ.filter (· < i), (⟨sp.symm (M j i, 0), hri j⟩ : I) • c j with hs
    have hsm : s ∈ Submodule.span I (c '' {j | j.1 < i.1}) := by
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
      simpa using hj
    have hs1 : φ ∘ s = fr *ᵥ (fun b => if b < i then M b i else 0) := by
      funext a
      show φ (s a) = _
      rw [hs, Finset.sum_apply, map_sum, Finset.sum_filter]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b < i
      · rw [if_pos hb, if_pos hb]
        show φ ((sp.symm (M b i, 0) : A) * c b a) = _
        rw [map_mul, hφa, RingEquiv.apply_symm_apply, hfr0, mul_comm]
        rfl
      · rw [if_neg hb, if_neg hb, mul_zero]
    have hs2 : ∀ a, ψ (s a) = 0 := by
      intro a
      rw [hs, Finset.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      show ψ ((sp.symm (M j i, 0) : A) * c j a) = 0
      rw [map_mul, hψa (c j a), hc2, mul_zero]
    have hcolD : φ ∘ ((y - 1) *ᵥ c i) = fr *ᵥ (fun b => if b < i then M b i else 0) + (g : K) • (fr *ᵥ W) := by
      have h1 : (fun a => M a i - if a = i then (1 : K) else 0) = (fun b => if b < i then M b i else 0) + (g : K) • W := by
        funext a
        by_cases hia : i ≤ a
        · have := hW a hia
          simp [not_lt.2 hia, this]
        · have hai := not_le.1 hia
          simp [hai, hW0 a hai, ne_of_lt hai]
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← h1, ← hD i, Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec]
    refine ⟨s, hsm, z, hzΛ, ?_⟩
    funext a
    apply sp.injective
    refine Prod.ext ?_ ?_
    · have h1 : φ (((y - 1) *ᵥ c i) a) = (fr *ᵥ (fun b => if b < i then M b i else 0)) a + (g : K) * (fr *ᵥ W) a :=
        congrFun hcolD a
      have h2 : φ (s a) = (fr *ᵥ (fun b => if b < i then M b i else 0)) a := congrFun hs1 a
      have h3 : φ (z a) = (fr *ᵥ W) a := by simp [hz, hφa]
      show φ (((y - 1) *ᵥ c i) a) = φ (s a + (g : A) * z a)
      rw [map_add, map_mul, map_natCast, h1, h2, h3]
    · have h1 : ψ (((y - 1) *ᵥ c i) a) = 0 := by
        rw [RingHom.map_mulVec]
        have : ψ ∘ c i = 0 := by
          funext b
          exact hc2 i b
        rw [this, Matrix.mulVec_zero]
        rfl
      show ψ (((y - 1) *ᵥ c i) a) = ψ (s a + (g : A) * z a)
      rw [h1, map_add, map_mul, hs2 a, hz0 a, mul_zero, add_zero]
end GlobalTheory.St.G.FirstColumn
