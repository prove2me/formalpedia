-- Prove2me | solution 1 for GlobalTheory.TopSteps.Repr.smul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:11.196078+00:00
-- url     : https://prove2.me/submissions/b8d47771-da32-4ea9-a09b-e0a98f5bae58

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddle
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAdd
import Theorems.hex_3a.hex_70.Thm_GlobalTheory_TopSteps_cocExtRep_apply
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_TopSteps_ext_coords
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_f6.hex_29.Thm_GlobalTheory_Models_DFun_map_exact_middle
import Theorems.hex_e6.hex_d3.Thm_GlobalTheory_Models_exists_ob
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


section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.TopSteps
private theorem exists_ob_extension_of_cocycle {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : Representation k G V) (w : G → V) (h1 : w 1 = 0)
    (hm : ∀ σ τ, w (σ * τ) = ρ σ (w τ) + w σ) :
    ∃ (E : Ob k G) (ι : (V × (Fin 1 → k)) ≃ₗ[k] (Fin E.m → k)),
      ∀ σ x t, E.ρ σ (ι (x, t)) = ι (ρ σ x + t 0 • w σ, t) := by
  obtain ⟨E, ι, hι⟩ := exists_ob (cocExtRep ρ
    (fun σ => (LinearMap.proj (R := k) (φ := fun _ : Fin 1 => k) 0).smulRight (w σ))
    (fun t => by simp [h1]) (fun σ τ t => by simp [hm, smul_add]))
  exact ⟨E, ι, fun σ x t => by rw [← hι, cocExtRep_apply]; simp⟩
private theorem map_zero_apply_eq_zero {k G : Type} [Field k] [Group G] {l n : ℕ} {R : RingPG k l}
    (F : DFun R n G) (A B : Ob k G) (hA : F.Obj A) (hB : F.Obj B) (i : ZMod n) (x : Vc k A.m) :
    F.map A B 0 i x = 0 := by
  have h0 : IsHom A B 0 := by
    intro σ y
    simp
  simpa using F.map_smul A B 0 0 hA hB h0 i x
private theorem map_map_eq_map_comp {k G : Type} [Field k] [Group G] {l n : ℕ} {R : RingPG k l}
    (F : DFun R n G) (A B C : Ob k G) (f : (Fin A.m → k) →ₗ[k] (Fin B.m → k))
    (g : (Fin B.m → k) →ₗ[k] (Fin C.m → k)) (hA : F.Obj A) (hB : F.Obj B) (hC : F.Obj C)
    (hf : IsHom A B f) (hg : IsHom B C g) (i : ZMod n) (x : Vc k A.m) :
    F.map B C g i (F.map A B f i x) = F.map A C (g ∘ₗ f) i x := by
  rw [F.map_comp A B C f g hA hB hC hf hg i]
  rfl
private theorem isHom_comp' {k G : Type} [Field k] [Group G] {A B C : Ob k G}
    {f : (Fin A.m → k) →ₗ[k] (Fin B.m → k)} {g : (Fin B.m → k) →ₗ[k] (Fin C.m → k)}
    (hf : IsHom A B f) (hg : IsHom B C g) : IsHom A C (g ∘ₗ f) := by
  intro σ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf σ x, hg σ (f x)]
private theorem exists_preimage_sub_smul_of_exact {k G : Type} [Field k] [Group G] (A E : Ob k G)
    (a : (Fin A.m → k) →ₗ[k] (Fin E.m → k)) (p : (Fin E.m → k) →ₗ[k] (Fin 1 → k)) (e : Fin E.m → k)
    (hx : Function.Exact a p) (he : p e = fun _ => 1) (y : Fin E.m → k) :
    ∃ x, a x = y - p y 0 • e := by
  refine (hx _).1 ?_
  funext i
  rw [Subsingleton.elim i 0]
  simp [he]
private theorem fin_one_funext_of_apply_zero_eq {k : Type} [Field k] (u v : Fin 1 → k) (h : u 0 = v 0) : u = v := by
  funext i
  rw [Subsingleton.elim i 0, h]
private theorem apply_rho_eq_of_isHom_trivial_character {k G : Type} [Field k] [Group G] (E : Ob k G)
    (p : (Fin E.m → k) →ₗ[k] (Fin 1 → k)) (hp : IsHom E (chr 1) p) (σ : G) (y : Fin E.m → k) :
    p (E.ρ σ y) = p y := by
  rw [hp σ y]
  simp [chr]
private theorem chr_one_rho_apply_eq {k G : Type} [Field k] [Group G] (σ : G) (v : Fin 1 → k) :
    (chr (1 : G →* kˣ)).ρ σ v = v := by
  simp [chr]
end GlobalTheory.TopSteps
end

set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopSteps
namespace GlobalTheory.TopSteps
namespace Repr
theorem _root_.solution {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n]
    {R : RingPG k l} (F : DFun R n G) (A : Ob k G) (c : k) (z z' : G → Fin A.m → k)
    (b g b' g' : ZMod n → Vc k A.m) (h : Repr F A z b g) (h' : Repr F A z' b' g') :
    Repr F A (c • z + z') (c • b + b') (c • g + g') := by
  obtain ⟨E, a, p, e, ε, hE, ha, hp, hai, hx, he, hz, hε⟩ := h
  obtain ⟨E', a', p', e', ε', hE', ha', hp', hai', hx', he', hz', hε'⟩ := h'
  obtain ⟨hz1, hzm, -⟩ := ext_coords A E z a p e ha hp hai hx he hz
  obtain ⟨hz1', hzm', -⟩ := ext_coords A E' z' a' p' e' ha' hp' hai' hx' he' hz'
  have hAo : F.Obj A := F.obj_sub A E a ha hai hE
  have h1o : F.Obj (chr 1) := F.obj_one
  have hpσ : ∀ σ y, p (E.ρ σ y) = p y := apply_rho_eq_of_isHom_trivial_character E p hp
  have hpσ' : ∀ σ y, p' (E'.ρ σ y) = p' y := apply_rho_eq_of_isHom_trivial_character E' p' hp'
  have hpa : ∀ x, p (a x) = 0 := fun x => (hx (a x)).2 ⟨x, rfl⟩
  have hpa' : ∀ x, p' (a' x) = 0 := fun x => (hx' (a' x)).2 ⟨x, rfl⟩
  have hpt : ∀ x (t : Fin 1 → k), p (a x + t 0 • e) = t := fun x t =>
    fin_one_funext_of_apply_zero_eq _ _ (by simp [hpa, he])
  have hpt' : ∀ x (t : Fin 1 → k), p' (a' x + t 0 • e') = t := fun x t =>
    fin_one_funext_of_apply_zero_eq _ _ (by simp [hpa', he'])
  have hEρ : ∀ σ x (t : Fin 1 → k), E.ρ σ (a x + t 0 • e) = a (A.ρ σ x + t 0 • z σ) + t 0 • e := by
    intro σ x t
    simp only [map_add, map_smul, hz σ, _root_.smul_add]
    rw [ha σ x]
    abel
  have hEρ' : ∀ σ x (t : Fin 1 → k), E'.ρ σ (a' x + t 0 • e') = a' (A.ρ σ x + t 0 • z' σ) + t 0 • e' := by
    intro σ x t
    simp only [map_add, map_smul, hz' σ, _root_.smul_add]
    rw [ha' σ x]
    abel
  obtain ⟨P, ιP, hιP⟩ := exists_ob (E.ρ.prod E'.ρ)
  have hPρ : ∀ σ y y', P.ρ σ (ιP (y, y')) = ιP (E.ρ σ y, E'.ρ σ y') := by
    intro σ y y'
    rw [← hιP]
    rfl
  obtain ⟨iL, hiL⟩ : ∃ f : (Fin E.m → k) →ₗ[k] (Fin P.m → k), ∀ y, f y = ιP (y, 0) :=
    ⟨ιP.toLinearMap ∘ₗ LinearMap.inl k _ _, fun y => rfl⟩
  obtain ⟨iR, hiR⟩ : ∃ f : (Fin E'.m → k) →ₗ[k] (Fin P.m → k), ∀ y, f y = ιP (0, y) :=
    ⟨ιP.toLinearMap ∘ₗ LinearMap.inr k _ _, fun y => rfl⟩
  obtain ⟨π1, hπ1⟩ : ∃ f : (Fin P.m → k) →ₗ[k] (Fin E.m → k), ∀ y y', f (ιP (y, y')) = y :=
    ⟨LinearMap.fst k _ _ ∘ₗ ιP.symm.toLinearMap, fun y y' => by simp⟩
  obtain ⟨δ, hδ⟩ : ∃ f : (Fin P.m → k) →ₗ[k] (Fin 1 → k), ∀ y y', f (ιP (y, y')) = p y - p' y' :=
    ⟨(p ∘ₗ LinearMap.fst k _ _ - p' ∘ₗ LinearMap.snd k _ _) ∘ₗ ιP.symm.toLinearMap, fun y y' => by simp⟩
  obtain ⟨S, ιS, hιS⟩ := exists_ob_extension_of_cocycle (A.ρ.prod A.ρ) (fun σ => (z σ, z' σ))
    (by simp [hz1, hz1']) (fun σ τ => by simp [hzm, hzm'])
  have hSρ : ∀ σ x x' (t : Fin 1 → k), S.ρ σ (ιS ((x, x'), t)) =
      ιS ((A.ρ σ x + t 0 • z σ, A.ρ σ x' + t 0 • z' σ), t) := by
    intro σ x x' t
    rw [hιS]
    rfl
  obtain ⟨E₂, ι₂, hι₂⟩ := exists_ob_extension_of_cocycle A.ρ (c • z + z') (by simp [hz1, hz1'])
    (fun σ τ => by
      simp only [Pi.add_apply, Pi.smul_apply, hzm, hzm', map_add, map_smul, _root_.smul_add]
      abel)
  obtain ⟨j, hj⟩ : ∃ f : (Fin S.m → k) →ₗ[k] (Fin P.m → k), ∀ (x x' : Fin A.m → k) (t : Fin 1 → k),
      f (ιS ((x, x'), t)) = ιP (a x + t 0 • e, a' x' + t 0 • e') := by
    refine ⟨ιP.toLinearMap ∘ₗ
      ((a ∘ₗ LinearMap.fst k (Fin A.m → k) (Fin A.m → k) ∘ₗ
            LinearMap.fst k ((Fin A.m → k) × (Fin A.m → k)) (Fin 1 → k) +
          ((LinearMap.proj (R := k) (φ := fun _ : Fin 1 => k) 0) ∘ₗ
            LinearMap.snd k ((Fin A.m → k) × (Fin A.m → k)) (Fin 1 → k)).smulRight e).prod
        (a' ∘ₗ LinearMap.snd k (Fin A.m → k) (Fin A.m → k) ∘ₗ
            LinearMap.fst k ((Fin A.m → k) × (Fin A.m → k)) (Fin 1 → k) +
          ((LinearMap.proj (R := k) (φ := fun _ : Fin 1 => k) 0) ∘ₗ
            LinearMap.snd k ((Fin A.m → k) × (Fin A.m → k)) (Fin 1 → k)).smulRight e')) ∘ₗ
      ιS.symm.toLinearMap, ?_⟩
    intro x x' t
    simp
  obtain ⟨q, hq⟩ : ∃ f : (Fin S.m → k) →ₗ[k] (Fin E₂.m → k), ∀ (x x' : Fin A.m → k) (t : Fin 1 → k),
      f (ιS ((x, x'), t)) = ι₂ (c • x + x', t) := by
    refine ⟨ι₂.toLinearMap ∘ₗ
      ((c • (LinearMap.fst k (Fin A.m → k) (Fin A.m → k) ∘ₗ
            LinearMap.fst k ((Fin A.m → k) × (Fin A.m → k)) (Fin 1 → k)) +
          LinearMap.snd k (Fin A.m → k) (Fin A.m → k) ∘ₗ
            LinearMap.fst k ((Fin A.m → k) × (Fin A.m → k)) (Fin 1 → k)).prod
        (LinearMap.snd k ((Fin A.m → k) × (Fin A.m → k)) (Fin 1 → k))) ∘ₗ ιS.symm.toLinearMap, ?_⟩
    intro x x' t
    simp
  obtain ⟨αS, hαS⟩ : ∃ f : (Fin A.m → k) →ₗ[k] (Fin S.m → k), ∀ x, f x = ιS ((x, 0), 0) :=
    ⟨ιS.toLinearMap ∘ₗ LinearMap.inl k _ _ ∘ₗ LinearMap.inl k _ _, fun x => rfl⟩
  obtain ⟨βS, hβS⟩ : ∃ f : (Fin A.m → k) →ₗ[k] (Fin S.m → k), ∀ x, f x = ιS ((0, x), 0) :=
    ⟨ιS.toLinearMap ∘ₗ LinearMap.inl k _ _ ∘ₗ LinearMap.inr k _ _, fun x => rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ f : (Fin A.m → k) →ₗ[k] (Fin E₂.m → k), ∀ x, f x = ι₂ (x, 0) :=
    ⟨ι₂.toLinearMap ∘ₗ LinearMap.inl k _ _, fun x => rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ f : (Fin E₂.m → k) →ₗ[k] (Fin 1 → k), ∀ x t, f (ι₂ (x, t)) = t :=
    ⟨LinearMap.snd k _ _ ∘ₗ ι₂.symm.toLinearMap, fun x t => by simp⟩
  have hiLH : IsHom E P iL := by
    intro σ y
    rw [hiL, hiL, hPρ, map_zero]
  have hiRH : IsHom E' P iR := by
    intro σ y
    rw [hiR, hiR, hPρ, map_zero]
  have hπ1H : IsHom P E π1 := by
    intro σ w
    obtain ⟨⟨y, y'⟩, rfl⟩ := ιP.surjective w
    rw [hPρ, hπ1, hπ1]
  have hδH : IsHom P (chr 1) δ := by
    intro σ w
    obtain ⟨⟨y, y'⟩, rfl⟩ := ιP.surjective w
    rw [hPρ, hδ, hδ, hpσ, hpσ', chr_one_rho_apply_eq]
  have hjH : IsHom S P j := by
    intro σ s
    obtain ⟨⟨⟨x, x'⟩, t⟩, rfl⟩ := ιS.surjective s
    rw [hSρ, hj, hj, hPρ, hEρ, hEρ']
  have hqH : IsHom S E₂ q := by
    intro σ s
    obtain ⟨⟨⟨x, x'⟩, t⟩, rfl⟩ := ιS.surjective s
    rw [hSρ, hq, hq, hι₂]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, _root_.smul_add, smul_smul, mul_comm c (t 0)]
    abel
  have hαH : IsHom A S αS := by
    intro σ x
    rw [hαS, hαS, hSρ]
    simp
  have hβH : IsHom A S βS := by
    intro σ x
    rw [hβS, hβS, hSρ]
    simp
  have ha₂H : IsHom A E₂ a₂ := by
    intro σ x
    rw [ha₂, ha₂, hι₂]
    simp
  have hp₂H : IsHom E₂ (chr 1) p₂ := by
    intro σ w
    obtain ⟨⟨x, t⟩, rfl⟩ := ι₂.surjective w
    rw [hι₂, hp₂, hp₂, chr_one_rho_apply_eq]
  have hPo : F.Obj P := by
    refine F.obj_sum E E' P iL iR hiLH hiRH ?_ hE hE'
    intro w
    obtain ⟨⟨y, y'⟩, rfl⟩ := ιP.surjective w
    refine ⟨(y, y'), ?_⟩
    rw [LinearMap.coprod_apply, hiL, hiR, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hjinj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    obtain ⟨⟨⟨x, x'⟩, t⟩, rfl⟩ := ιS.surjective s
    rw [hj] at hs
    have hs' := ιP.injective (hs.trans (map_zero ιP).symm)
    have h1 : a x + t 0 • e = 0 := by simpa using congrArg Prod.fst hs'
    have h2 : a' x' + t 0 • e' = 0 := by simpa using congrArg Prod.snd hs'
    have ht : t = 0 := by
      calc t = p (a x + t 0 • e) := (hpt x t).symm
        _ = 0 := by rw [h1, map_zero]
    subst ht
    have hx0 : x = 0 := hai (by simpa using h1)
    have hx0' : x' = 0 := hai' (by simpa using h2)
    subst hx0 hx0'
    simp
  have hjδ : Function.Exact j δ := by
    intro w
    obtain ⟨⟨y, y'⟩, rfl⟩ := ιP.surjective w
    rw [hδ, sub_eq_zero]
    constructor
    · intro hyy
      obtain ⟨x, hx1⟩ := exists_preimage_sub_smul_of_exact A E a p e hx he y
      obtain ⟨x', hx1'⟩ := exists_preimage_sub_smul_of_exact A E' a' p' e' hx' he' y'
      refine ⟨ιS ((x, x'), p y), ?_⟩
      rw [hj, hx1, hx1', hyy]
      simp
    · rintro ⟨s, hs⟩
      obtain ⟨⟨⟨x, x'⟩, t⟩, rfl⟩ := ιS.surjective s
      rw [hj] at hs
      obtain ⟨hs1, hs2⟩ := Prod.mk.inj (ιP.injective hs)
      rw [← hs1, ← hs2, hpt, hpt']
  have hδsurj : Function.Surjective δ := by
    intro v
    refine ⟨ιP (v 0 • e, 0), ?_⟩
    rw [hδ, map_zero, sub_zero, map_smul, he]
    funext i
    rw [Subsingleton.elim i 0]
    simp
  have hqsurj : Function.Surjective q := by
    intro w
    obtain ⟨⟨x, t⟩, rfl⟩ := ι₂.surjective w
    exact ⟨ιS ((0, x), t), by rw [hq, smul_zero, zero_add]⟩
  have hSo : F.Obj S := F.obj_sub S P j hjH hjinj hPo
  have hE₂o : F.Obj E₂ := F.obj_quot S E₂ q hqH hqsurj hSo
  have ha₂inj : Function.Injective a₂ := by
    intro x y hxy
    rw [ha₂, ha₂] at hxy
    exact (Prod.mk.inj (ι₂.injective hxy)).1
  have ha₂ex : Function.Exact a₂ p₂ := by
    intro w
    obtain ⟨⟨x, t⟩, rfl⟩ := ι₂.surjective w
    rw [hp₂]
    constructor
    · rintro rfl
      exact ⟨x, ha₂ x⟩
    · rintro ⟨y, hy⟩
      rw [ha₂] at hy
      exact (Prod.mk.inj (ι₂.injective hy)).2.symm
  have hρe : ∀ σ, E₂.ρ σ (ι₂ (0, fun _ => 1)) = ι₂ (0, fun _ => 1) + a₂ ((c • z + z') σ) := by
    intro σ
    rw [hι₂, ha₂, ← map_add]
    simp
  have hX : ∀ i, F.map P (chr 1) δ i (F.map E P iL i (ε i) + F.map E' P iR i (ε' i)) = 0 := by
    intro i
    have hδl : δ ∘ₗ iL = p := LinearMap.ext fun y => by
      rw [LinearMap.comp_apply, hiL, hδ, map_zero, sub_zero]
    have hδr : δ ∘ₗ iR = (-1 : k) • p' := LinearMap.ext fun y => by
      rw [LinearMap.comp_apply, hiR, hδ, map_zero, zero_sub, LinearMap.smul_apply, neg_one_smul]
    rw [map_add, map_map_eq_map_comp F E P (chr 1) iL δ hE hPo h1o hiLH hδH,
      map_map_eq_map_comp F E' P (chr 1) iR δ hE' hPo h1o hiRH hδH, hδl, hδr,
      F.map_smul E' (chr 1) p' (-1) hE' h1o hp', (hε i).1, (hε' i).1]
    simp
  have hlift : ∀ i, ∃ s, F.map S P j i s = F.map E P iL i (ε i) + F.map E' P iR i (ε' i) :=
    fun i => (DFun.map_exact_middle F S P (chr 1) j δ hPo hjH hδH hjinj hδsurj hjδ i _).1 (hX i)
  choose εS hεS using hlift
  have hjα : j ∘ₗ αS = iL ∘ₗ a := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hαS, hj, hiL]
    simp
  have hjβ : j ∘ₗ βS = iR ∘ₗ a' := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hβS, hj, hiR]
    simp
  have hqα : q ∘ₗ αS = c • a₂ := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, hαS, hq, LinearMap.smul_apply, ha₂, ← map_smul]
    simp
  have hqβ : q ∘ₗ βS = a₂ := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, hβS, hq, ha₂, smul_zero, zero_add]
  have hπl : π1 ∘ₗ iL = LinearMap.id := LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, hiL, hπ1, LinearMap.id_apply]
  have hπr : π1 ∘ₗ iR = 0 := LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, hiR, hπ1, LinearMap.zero_apply]
  have hpq : p₂ ∘ₗ q = p ∘ₗ (π1 ∘ₗ j) := LinearMap.ext fun s => by
    obtain ⟨⟨⟨x, x'⟩, t⟩, rfl⟩ := ιS.surjective s
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hq, hp₂, hj, hπ1, hpt]
  have rhsφ : ∀ i, F.map S P j i (F.map A S αS i (b i) + F.map A S βS i (b' i)) =
      F.map E P iL i (F.map A E a i (b i)) + F.map E' P iR i (F.map A E' a' i (b' i)) := by
    intro i
    rw [map_add, map_map_eq_map_comp F A S P αS j hAo hSo hPo hαH hjH, map_map_eq_map_comp F A S P βS j hAo hSo hPo hβH hjH,
      hjα, hjβ, map_map_eq_map_comp F A E P a iL hAo hE hPo ha hiLH, map_map_eq_map_comp F A E' P a' iR hAo hE' hPo ha' hiRH]
  have rhsγ : ∀ i, F.map S P j i (F.map A S αS i (g i) + F.map A S βS i (g' i)) =
      F.map E P iL i (F.map A E a i (g i)) + F.map E' P iR i (F.map A E' a' i (g' i)) := by
    intro i
    rw [map_add, map_map_eq_map_comp F A S P αS j hAo hSo hPo hαH hjH, map_map_eq_map_comp F A S P βS j hAo hSo hPo hβH hjH,
      hjα, hjβ, map_map_eq_map_comp F A E P a iL hAo hE hPo ha hiLH, map_map_eq_map_comp F A E' P a' iR hAo hE' hPo ha' hiRH]
  have hSφ : ∀ i, (F.D S).φ i (εS (i - 1)) - εS i = F.map A S αS i (b i) + F.map A S βS i (b' i) := by
    intro i
    apply F.map_inj S P j hSo hPo hjH hjinj i
    rw [map_sub, F.map_φ S P j hSo hPo hjH, hεS, hεS, rhsφ, map_add, (hε i).2.1, (hε' i).2.1, map_sub, map_sub,
      F.map_φ E P iL hE hPo hiLH, F.map_φ E' P iR hE' hPo hiRH]
    abel
  have hSγ : ∀ i, (F.D S).γ i (εS i) - εS i = F.map A S αS i (g i) + F.map A S βS i (g' i) := by
    intro i
    apply F.map_inj S P j hSo hPo hjH hjinj i
    rw [map_sub, F.map_γ S P j hSo hPo hjH, hεS, rhsγ, map_add, (hε i).2.2, (hε' i).2.2, map_sub, map_sub,
      F.map_γ E P iL hE hPo hiLH, F.map_γ E' P iR hE' hPo hiRH]
    abel
  refine ⟨E₂, a₂, p₂, ι₂ (0, fun _ => 1), fun i => F.map S E₂ q i (εS i), hE₂o, ha₂H, hp₂H, ha₂inj,
    ha₂ex, hp₂ _ _, hρe, fun i => ⟨?_, ?_, ?_⟩⟩
  · dsimp only
    rw [map_map_eq_map_comp F S E₂ (chr 1) q p₂ hSo hE₂o h1o hqH hp₂H, hpq,
      ← map_map_eq_map_comp F S E (chr 1) (π1 ∘ₗ j) p hSo hE h1o (isHom_comp' hjH hπ1H) hp,
      ← map_map_eq_map_comp F S P E j π1 hSo hPo hE hjH hπ1H, hεS, map_add,
      map_map_eq_map_comp F E P E iL π1 hE hPo hE hiLH hπ1H, map_map_eq_map_comp F E' P E iR π1 hE' hPo hE hiRH hπ1H,
      hπl, hπr, F.map_id E hE i, map_zero_apply_eq_zero F E' E hE' hE, LinearMap.id_apply, add_zero, (hε i).1]
  · dsimp only
    have h := congrArg (F.map S E₂ q i) (hSφ i)
    rw [map_sub, F.map_φ S E₂ q hSo hE₂o hqH, map_add, map_map_eq_map_comp F A S E₂ αS q hAo hSo hE₂o hαH hqH,
      map_map_eq_map_comp F A S E₂ βS q hAo hSo hE₂o hβH hqH, hqα, hqβ, F.map_smul A E₂ a₂ c hAo hE₂o ha₂H] at h
    rw [h, Pi.add_apply, Pi.smul_apply, map_add, LinearMap.map_smul_of_tower]
  · dsimp only
    have h := congrArg (F.map S E₂ q i) (hSγ i)
    rw [map_sub, F.map_γ S E₂ q hSo hE₂o hqH, map_add, map_map_eq_map_comp F A S E₂ αS q hAo hSo hE₂o hαH hqH,
      map_map_eq_map_comp F A S E₂ βS q hAo hSo hE₂o hβH hqH, hqα, hqβ, F.map_smul A E₂ a₂ c hAo hE₂o ha₂H] at h
    rw [h, Pi.add_apply, Pi.smul_apply, map_add, LinearMap.map_smul_of_tower]
end Repr
end GlobalTheory.TopSteps
