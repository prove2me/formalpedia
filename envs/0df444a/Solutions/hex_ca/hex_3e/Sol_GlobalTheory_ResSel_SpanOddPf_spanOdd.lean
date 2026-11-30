-- Prove2me | solution 1 for GlobalTheory.ResSel.SpanOddPf.spanOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:42.504547+00:00
-- url     : https://prove2.me/submissions/b561980c-b987-432e-bfe4-cb0883730b11

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
import Theorems.hex_88.hex_12.Thm_GlobalTheory_ResSel_SpanOddPf_span_abstract
import Theorems.hex_0d.hex_d6.Thm_GlobalTheory_ResSel_SpanOddPf_matOf_apply
import Theorems.hex_01.hex_c0.Thm_GlobalTheory_ResSel_SpanOddPf_repOn_one_apply
import Theorems.hex_13.hex_5b.Thm_GlobalTheory_ResSel_SpanOddPf_indep_on
import Theorems.hex_0c.hex_33.Thm_GlobalTheory_ResSel_SpanOddPf_eps0_conj
import Theorems.hex_66.hex_01.Thm_GlobalTheory_ResSel_SpanOddPf_conj_conjHom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_43.Thm_GlobalTheory_ResSel_IsCj_unique
import Theorems.hex_71.hex_72.Thm_GlobalTheory_ResSel_IsDual_unique
import Theorems.hex_c2.hex_ff.Thm_GlobalTheory_TwSys_TameScalar_exists_scalar_tmat_of_tame_inertia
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
noncomputable section
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedNoJump (conjHom conjElt_apply conj_conj conj_symm)
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
namespace GlobalTheory.ResSel.SpanOddPf
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X)
    (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → SpanOdd i s := by
  intro D N X bkP i s hG K _ _ _ _ hK hni ρ hρ z hz L hL n n' x y hx hy c hc
  obtain ⟨hA1, hA2, ⟨A, hA⟩, -, -, -, -⟩ := hG
  obtain ⟨-, hnorm, hcj, hcen, htriv⟩ := hL
  obtain ⟨d, hd, hd2, hd1, hε⟩ := GlobalTheory.TwSys.TameScalar.exists_scalar_tmat_of_tame_inertia D N X bkP i s z hA1 hz
  set φ := algebraMap (X.O0 i) K with hφ
  let ψ : IsLocalRing.ResidueField (X.O0 i) →+* K := Ideal.Quotient.lift _ φ hK
  have hψ : ∀ a, ψ (IsLocalRing.residue _ a) = φ a := fun a => rfl
  set σ := conjHom X.cc_cm with hσ
  have hσc : ∀ g, IsCj X g (σ g) := fun g x => rfl
  set ρ₁ := matOf (Tgl i s) K with hρ₁
  set ρ₂ := matOf ρ K with hρ₂
  let ε : GE N → K := fun g => φ ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i)
  have hε0 : ∀ g, ε g ≠ 0 := fun g => ((eps0 X i g).isUnit.map φ).ne_zero
  have e₁ : ∀ g, ρ₁ g = (Tmat i s g).map φ := fun g => by rw [hρ₁, matOf_apply, Tgl_coe]
  have e₂ : ∀ g, ρ₂ g = ε g • (ρ₁ g⁻¹)ᵀ := fun g => by
    rw [hρ₂, matOf_apply, hρ g, Tdual, ← Tgl_coe, ← Matrix.coe_units_inv, ← map_inv, hρ₁, matOf_apply]
    ext a b
    simp [ε, hφ]
  set A' := (A : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)).map φ with hA'
  set B' := ((A⁻¹ : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)).map φ with hB'
  have hAB : A' * B' = 1 := by rw [hA', hB', ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hBA : B' * A' = 1 := by rw [hA', hB', ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have sd : ∀ g, ρ₂ (σ g) = ε g ^ D.R.t • (A' * ρ₁ g * B') := fun g => by
    rw [hρ₂, matOf_apply, hρ, hA g (σ g) (hσc g), Matrix.map_mul, Matrix.map_mul, e₁, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext a b
    simp [ε, hφ]
  have hL₁ : ∀ h ∈ L, ρ₁ h = 1 := fun h hh => by
    have : (Tmat i s h).map φ = ((Tmat i s h).map (IsLocalRing.residue _)).map ψ := rfl
    rw [e₁, this, (htriv h hh).1, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hL₂ : ∀ h ∈ L, ρ₂ h = 1 := fun h hh => by
    have : ε h = 1 := by
      change φ _ = 1
      rw [← hψ, (htriv h hh).2, map_one]
    rw [e₂, this, hL₁ _ (L.inv_mem hh), one_smul, transpose_one]
  have hεz : ε z = 1 := by simp [ε, hε]
  set d' := φ (d : X.O0 i) with hd'
  have hd0 : d' ≠ 0 := (d.isUnit.map φ).ne_zero
  have hd1' : d' ≠ 1 := by
    have := (hd1.map φ).ne_zero
    rwa [map_sub, map_one, sub_ne_zero] at this
  have hd2' : d' ≠ d'⁻¹ := by
    have := (hd2.map φ).ne_zero
    rw [map_sub, map_one, map_pow, sub_ne_zero] at this
    intro h
    apply this
    rw [sq, ← hd']
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ hd0
  have z₁ : ρ₁ z = d' • (1 : Matrix (Fin D.R.r) (Fin D.R.r) K) := by
    rw [e₁, hd]
    ext a b
    simp [hd', Matrix.one_apply, apply_ite φ]
  have z₂ : ρ₂ z = d'⁻¹ • (1 : Matrix (Fin D.R.r) (Fin D.R.r) K) := by
    have h1 : ρ₁ z⁻¹ * ρ₁ z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [z₁, Matrix.mul_smul, mul_one] at h1
    have h3 : ρ₁ z⁻¹ = d'⁻¹ • (1 : Matrix (Fin D.R.r) (Fin D.R.r) K) := by rw [← h1, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    rw [e₂, hεz, h3, one_smul, transpose_smul, transpose_one]
  have z₃ : ρ₂ (σ z) = d' • (1 : Matrix (Fin D.R.r) (Fin D.R.r) K) := by
    rw [sd, hεz, one_pow, one_smul, z₁, Matrix.mul_smul, mul_one, Matrix.smul_mul, hAB]
  have z₄ : ρ₁ (σ z) = d'⁻¹ • (1 : Matrix (Fin D.R.r) (Fin D.R.r) K) := by
    have h1 := sd (σ z)
    have h3 : ε (σ z) = 1 := by
      rw [← hεz]
      simp only [ε, hσ, eps0_conj]
    rw [hσ, conj_conjHom, ← hσ, z₂, h3, one_pow, one_smul] at h1
    have h4 : ρ₁ (σ z) = B' * (A' * ρ₁ (σ z) * B') * A' := by
      rw [← mul_assoc, ← mul_assoc, hBA, one_mul, mul_assoc, hBA, mul_one]
    rw [h4, ← h1, Matrix.mul_smul, mul_one, Matrix.smul_mul, hBA]
  have s₁ : Submodule.span K (Set.range ρ₁) = ⊤ := by
    have h1 : ∀ M : Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (X.O0 i)),
        M.map ψ ∈ Submodule.span K (Set.range ρ₁) := by
      intro M
      have hM : M ∈ Submodule.span (IsLocalRing.ResidueField (X.O0 i)) (Set.range (rbar X i s)) := by
        rw [hA2.1]; trivial
      induction hM using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨g, rfl⟩ := h
        have : (rbar X i s g).map ψ = φ ((chiS i s g : (X.O0 i)ˣ) : X.O0 i) • ρ₁ g := by
          rw [e₁]
          ext a b
          simp only [rbar, Tmat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hψ]
          rw [← map_mul, Units.mul_inv_cancel_left]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
      | zero => rw [Matrix.map_zero _ (map_zero ψ)]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [Matrix.map_add _ (map_add ψ)]; exact Submodule.add_mem _ ha hb
      | smul t a _ ha =>
        have : (t • a).map ψ = ψ t • a.map ψ := by ext; simp
        rw [this]; exact Submodule.smul_mem _ _ ha
    rw [eq_top_iff]
    intro M _
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    have : Matrix.single a b (M a b) = M a b • (Matrix.single a b 1).map ψ := by
      rw [Matrix.map_single, map_one, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (h1 _)
  have s₂ : Submodule.span K (Set.range (ρ₂.comp σ)) = ⊤ := by
    have h1 : ∀ M : Matrix (Fin D.R.r) (Fin D.R.r) K, A' * M * B' ∈ Submodule.span K (Set.range (ρ₂.comp σ)) := by
      intro M
      have hM : M ∈ Submodule.span K (Set.range ρ₁) := by rw [s₁]; trivial
      induction hM using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨g, rfl⟩ := h
        have : A' * ρ₁ g * B' = (ε g ^ D.R.t)⁻¹ • ρ₂ (σ g) := by
          rw [sd, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (hε0 g)), one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
      | zero => rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [mul_add, add_mul]; exact Submodule.add_mem _ ha hb
      | smul t a _ ha => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ ha
    rw [eq_top_iff]
    intro M _
    have := h1 (B' * M * A')
    rwa [← mul_assoc, ← mul_assoc, hAB, one_mul, mul_assoc, hAB, mul_one] at this
  have hdet : ¬ ∃ A₁ : Matrix (Fin D.R.r) (Fin D.R.r) K, IsUnit A₁ ∧ ∀ g, ρ₂ (σ g) * A₁ = A₁ * ρ₁ g := by
    rintro ⟨A₁, hu, h⟩
    refine hni ⟨A₁, hu, fun g g' hg => ?_⟩
    obtain rfl : g' = σ g := hg.unique (hσc g)
    have := h g
    rwa [hρ₂, matOf_apply, hρ, e₁] at this
  exact span_abstract ρ₁ ρ₂ σ L z d' d'⁻¹ (fun h hh => (hcj h _ (hσc h)).1 hh) hL₁ hL₂ hd2' z₁ z₂ z₃ z₄ s₁ s₂ hdet
    (fun a => (x a).1) (fun b => (y b).1)
    (fun a g h => by rw [← repOn_one_apply]; exact (x a).2.2 g h)
    (fun a g h => by rw [← repOn_one_apply]; exact (y a).2.2 g h)
    (indep_on _ K L z d' hL₁ hcen z₁ hd1' x hx)
    (indep_on _ K L z d'⁻¹ hL₂ hcen z₂ (by simpa using hd1') y hy) c
    (fun h hh => hc h hh _ (hσc h))
end GlobalTheory.ResSel.SpanOddPf
