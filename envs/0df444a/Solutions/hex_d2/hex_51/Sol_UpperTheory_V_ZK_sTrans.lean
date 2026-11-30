-- Prove2me | solution 1 for UpperTheory.V.ZK.sTrans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:53.273936+00:00
-- url     : https://prove2.me/submissions/f178fc9d-5947-4548-b63a-f06df6211cb9

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_81.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SChain
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SPrism
import Definitions.hex_77.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_STrans
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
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
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_75.hex_9b.Thm_UpperTheory_V_ZK_sChain
import Theorems.hex_1a.hex_7a.Thm_UpperTheory_V_ZK_sPrism
import Theorems.hex_98.hex_89.Thm_UpperTheory_V_ZK_toInh_single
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single
attribute [local simp] UpperTheory.V.ZK.toInh_single


section
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace UpperTheory.V.ZK.Trans
section Abstract
variable (A : Type) [CommRing A] {G H X Y M : Type} [Group G] [Group H] [CommGroup M]
variable {A}
private theorem tr_single [Fintype X] (a : G → X → X) (c : G → X → M) {m : ℕ} (g : Fin m → G) :
    tr A a c m (Finsupp.single g 1) = ∑ x, Finsupp.single (term a c x g) 1 := by
  simp [tr]
private theorem IsCoc.c_one {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) : c 1 x = 1 := by
  have := h.c_mul 1 1 x
  rw [one_mul, h.a_one] at this
  exact (mul_eq_left.1 this.symm)
private theorem IsCoc.term_eq {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ} (g : Fin m → G)
    (i : Fin m) : term a c x g i = (c (Fin.partialProd g i.castSucc) x)⁻¹ * c (Fin.partialProd g i.succ) x := by
  rw [Fin.partialProd_succ, h.c_mul, inv_mul_cancel_left]; rfl
private theorem IsCoc.pp {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ} (g : Fin m → G)
    (i : Fin (m + 1)) : Fin.partialProd (term a c x g) i = c (Fin.partialProd g i) x := by
  induction i using Fin.induction with
  | zero => simp [h.c_one]
  | succ i ih => rw [Fin.partialProd_succ, ih, h.term_eq, mul_inv_cancel_left]
private theorem IsCoc.contract {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ}
    (g : Fin (m + 1) → G) (j : Fin (m + 1)) :
    term a c x (Fin.contractNth j (· * ·) g) = Fin.contractNth j (· * ·) (term a c x g) := by
  funext i
  rw [← Fin.inv_partialProd_mul_eq_contractNth, h.pp, h.pp, h.term_eq, Fin.partialProd_contractNth]
  simp only [Function.comp_apply, Fin.succ_succAbove_succ]
private theorem IsCoc.tail {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ}
    (g : Fin (m + 1) → G) :
    (fun i : Fin m => term a c x g i.succ) = term a c (a (g 0) x) (fun i => g i.succ) := by
  funext i
  simp only [term]
  rw [← Fin.succ_castSucc, Fin.partialProd_succ', h.a_mul]
  rfl
private theorem bd_single {m : ℕ} (g : Fin (m + 1) → G) : bd A G m (Finsupp.single g 1) =
    Finsupp.single (fun i => g i.succ) 1 +
      ∑ j : Fin (m + 1), ((-1 : A) ^ ((j : ℕ) + 1)) • Finsupp.single (Fin.contractNth j (· * ·) g) 1 := by
  simp only [bd, Finsupp.linearCombination_single, one_smul]
private theorem cm_single (f : G →* H) {m : ℕ} (g : Fin m → G) :
    cm A f m (Finsupp.single g 1) = Finsupp.single (fun i => f (g i)) 1 := by
  simp [cm]
private theorem ext1 {B : Type} [AddCommGroup B] [Module A B] {m : ℕ} {f f' : Ch A G m →ₗ[A] B}
    (h : ∀ g, f (Finsupp.single g 1) = f' (Finsupp.single g 1)) : f = f' :=
  Finsupp.lhom_ext' fun g => LinearMap.ext_ring (h g)
private theorem IsCoc.tr_bd [Fintype X] {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (m : ℕ)
    (z : Ch A G (m + 1)) : bd A M m (tr A a c (m + 1) z) = tr A a c m (bd A G m z) := by
  refine LinearMap.congr_fun (ext1 (f := (bd A M m).comp (tr A a c (m + 1)))
    (f' := (tr A a c m).comp (bd A G m)) fun g => ?_) z
  simp only [LinearMap.comp_apply, tr_single, bd_single, map_sum, map_add, map_smul, Finset.sum_add_distrib,
    Finset.smul_sum, h.contract, h.tail]
  congr 1
  · exact Equiv.sum_comp (h.perm (g 0)) fun x => Finsupp.single (term a c x fun i => g i.succ) (1 : A)
  · exact Finset.sum_comm
private theorem IsCoc.tr_Bd [Fintype X] {a : G → X → X} {c : G → X → M} (h : IsCoc a c) {m : ℕ}
    {z : Ch A G m} (hz : Bd z) : Bd (tr A a c m z) := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨_, h.tr_bd m y⟩
private theorem pp_map (f : G →* H) {m : ℕ} (g : Fin m → G) (j : Fin (m + 1)) :
    Fin.partialProd (fun i => f (g i)) j = f (Fin.partialProd g j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, ih, map_mul]
private theorem tr_pull [Fintype X] [Fintype Y] (f : G →* H) (p : X → Y) {a : G → X → X} {c : G → X → M}
    {a' : H → Y → Y} {c' : H → Y → M} (ha : ∀ g x, p (a g x) = a' (f g) (p x))
    (hc : ∀ g x, c g x = c' (f g) (p x)) (hp : ∀ y, (Nat.card {x // p x = y} : A) = 1) (m : ℕ) (z : Ch A G m) :
    tr A a c m z = tr A a' c' m (cm A f m z) := by
  classical
  refine LinearMap.congr_fun (ext1 (f := tr A a c m) (f' := (tr A a' c' m).comp (cm A f m)) fun g => ?_) z
  simp only [LinearMap.comp_apply, tr_single, cm_single]
  have h1 : ∀ x, term a c x g = term a' c' (p x) fun i => f (g i) := fun x => by
    funext i
    simp only [term, pp_map, hc, ha]
  simp only [h1]
  rw [← Finset.sum_fiberwise Finset.univ p]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Finsupp.single (term a' c' y fun i => f (g i)) (1 : A))
    fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, ← Nat.cast_smul_eq_nsmul A,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hp, one_smul]
private theorem tr_sum [Fintype X] [Fintype Y] (a : G → X → X) (c : G → X → M) (a' : G → Y → Y) (c' : G → Y → M)
    (m : ℕ) (z : Ch A G m) :
    tr A (fun g => Sum.map (a g) (a' g)) (fun g => Sum.elim (c g) (c' g)) m z = tr A a c m z + tr A a' c' m z := by
  refine LinearMap.congr_fun (ext1 (f := tr A (fun g => Sum.map (a g) (a' g)) (fun g => Sum.elim (c g) (c' g)) m)
    (f' := tr A a c m + tr A a' c' m) fun g => ?_) z
  simp only [LinearMap.add_apply, tr_single, Fintype.sum_sum_type]
  rfl
private theorem card_id (y : X) : (Nat.card {x // id x = y} : A) = 1 := by simp
private theorem tr_cob [Fintype X] {a : G → X → X} {c c' : G → X → M} (h : IsCoc a c) (h' : IsCoc a c') (b : X → M)
    (hb : ∀ g x, c' g x = (b x)⁻¹ * c g x * b (a g x)) {m : ℕ} {z : Ch A G (m + 1)} (hz : Cyc z) :
    Bd (tr A a c' (m + 1) z - tr A a c (m + 1) z) := by
  letI : MulAction G X :=
    { smul := fun g x => a g⁻¹ x
      one_smul := fun x => show a 1⁻¹ x = x by rw [inv_one, h.a_one]
      mul_smul := fun g g' x => show a (g * g')⁻¹ x = a g⁻¹ (a g'⁻¹ x) by rw [mul_inv_rev, h.a_mul] }
  have hs : ∀ (g : G) (n : X → M) (x : X), (mulAutArrow g n) x = n (a g x) := fun g n x =>
    show n (a g⁻¹⁻¹ x) = _ by rw [inv_inv]
  let W := (X → M) ⋊[mulAutArrow] G
  let aW : W → X → X := fun w => a w.right
  let cW : W → X → M := fun w => w.left
  have hW : IsCoc aW cW := ⟨h.a_one, fun g g' x => h.a_mul _ _ x, fun g g' x => by
    simp only [cW, aW, W, SemidirectProduct.mul_left, Pi.mul_apply, hs]⟩
  let ρ : ∀ {d : G → X → M}, IsCoc a d → (G →* W) := fun {d} hd => MonoidHom.mk' (fun g => ⟨d g, g⟩) fun g g' => by
    refine SemidirectProduct.ext (funext fun x => ?_) rfl
    simp only [W, SemidirectProduct.mul_left, Pi.mul_apply, hs, hd.c_mul]
  have e : ∀ {d : G → X → M} (hd : IsCoc a d), tr A a d (m + 1) z = tr A aW cW (m + 1) (cm A (ρ hd) (m + 1) z) :=
    fun {d} hd => tr_pull (ρ hd) id (a := a) (c := d) (a' := aW) (c' := cW) (fun _ _ => rfl) (fun _ _ => rfl) card_id _ _
  let β : W := SemidirectProduct.inl b
  have e2 : ρ h' = (MulAut.conj β⁻¹).toMonoidHom.comp (ρ h) := by
    ext g : 1
    show (⟨c' g, g⟩ : W) = β⁻¹ * ⟨c g, g⟩ * β⁻¹⁻¹
    refine SemidirectProduct.ext (funext fun x => ?_) (by simp [β, W])
    simp [β, W, hs, hb, h.a_one]
  obtain ⟨-, s2, s3, -, -⟩ := sChain A
  rw [e h, e h', ← map_sub, e2, s3]
  refine hW.tr_Bd ⟨prism A β (m + 1) (cm A (ρ h) (m + 1) z), ?_⟩
  rw [← sPrism A W β m, s2, show bd A G m z = 0 from hz, map_zero, map_zero, add_zero]
end Abstract
section Lines
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {G : Type} [Group G] {A : Type} [CommRing A]
private theorem lam_homog : Homog (lam k V) := (exists_homog k V).choose_spec
private theorem la_mk (ρ : G →* (V ≃ₗ[k] V)) (g : G) {v : V} (hv : v ≠ 0) :
    la ρ g (Projectivization.mk k v hv) = Projectivization.mk k ((ρ g)⁻¹ v) (ne0 _ hv) := rfl
private theorem quot_mk {l : V → kˣ} (hl : Homog l) {l' : W → kˣ} (hl' : Homog l') (e : V ≃ₗ[k] W) {v : V}
    (hv : v ≠ 0) : l (Projectivization.mk k v hv).rep / l' (e (Projectivization.mk k v hv).rep) = l v / l' (e v) := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  rw [← hu, show e (u • v) = u • e v by simp [Units.smul_def], hl _ _ hv, hl' _ _ (ne0 e hv), mul_div_mul_left_eq_div]
private theorem lc_mk (ρ : G →* (V ≃ₗ[k] V)) {l : V → kˣ} (hl : Homog l) (g : G) {v : V} (hv : v ≠ 0) :
    lc ρ l g (Projectivization.mk k v hv) = l v / l ((ρ g)⁻¹ v) := quot_mk hl hl _ hv
private theorem isCoc (ρ : G →* (V ≃ₗ[k] V)) {l : V → kˣ} (hl : Homog l) : IsCoc (la ρ) (lc ρ l) where
  a_one x := by simp [la]
  a_mul g h x := by simp only [la, map_mul, mul_inv_rev, mul_smul]
  c_mul g h x := by
    induction x using Projectivization.ind with
    | h v hv =>
      rw [la_mk, lc_mk ρ hl, lc_mk ρ hl, lc_mk ρ hl, map_mul, mul_inv_rev, LinearEquiv.mul_apply, div_mul_div_cancel]
private theorem indep [Fintype (ℙ k V)] (ρ : G →* (V ≃ₗ[k] V)) {l l' : V → kˣ} (hl : Homog l) (hl' : Homog l')
    {m : ℕ} {z : Ch A G (m + 1)} (hz : Cyc z) :
    Bd (tr A (la ρ) (lc ρ l') (m + 1) z - tr A (la ρ) (lc ρ l) (m + 1) z) := by
  refine tr_cob (isCoc ρ hl) (isCoc ρ hl') (fun x => l x.rep / l' (LinearEquiv.refl k V x.rep)) (fun g x => ?_) hz
  induction x using Projectivization.ind with
  | h v hv =>
    rw [la_mk, lc_mk ρ hl, lc_mk ρ hl', quot_mk hl hl', quot_mk hl hl']
    simp only [LinearEquiv.refl_apply, inv_div, div_mul_div_cancel]
private theorem theta_cm [Finite V] {m : ℕ} {t : Ch A kˣ (m + 1) →ₗ[A] A} (ht : ∀ z, Bd z → t z = 0)
    (ρ : G →* (V ≃ₗ[k] V)) {l : V → kˣ} (hl : Homog l) {z : Ch A G (m + 1)} (hz : Cyc z) :
    theta k t V (cm A ρ (m + 1) z) = t (tr A (la ρ) (lc ρ l) (m + 1) z) := by
  have h := ht _ (indep ρ hl lam_homog hz)
  rw [map_sub, sub_eq_zero] at h
  rw [← h, tr_pull ρ id (a := la ρ) (c := lc ρ (lam k V)) (a' := la (MonoidHom.id _)) (c' := lc (MonoidHom.id _) (lam k V))
    (fun _ _ => rfl) (fun _ _ => rfl) card_id]
  rfl
private theorem cm_id {m : ℕ} (z : Ch A G m) : cm A (MonoidHom.id G) m z = z :=
  LinearMap.congr_fun (ext1 (f := cm A (MonoidHom.id G) m) (f' := LinearMap.id) fun g => by
    rw [cm_single]; rfl) z
private theorem theta_iso [Finite V] [Finite W] {m : ℕ} {t : Ch A kˣ (m + 1) →ₗ[A] A} (ht : ∀ z, Bd z → t z = 0)
    (φ : V ≃ₗ[k] W) {z : Ch A (V ≃ₗ[k] V) (m + 1)} (hz : Cyc z) :
    theta k t W (cm A (cj φ) (m + 1) z) = theta k t V z := by
  have hl : Homog fun w : W => lam k V (φ.symm w) := fun u w hw => by
    simp only [show φ.symm (u • w) = u • φ.symm w by simp [Units.smul_def]]
    exact lam_homog _ _ (ne0 _ hw)
  rw [theta_cm ht _ hl hz, tr_pull (MonoidHom.id _) (Projectivization.map φ.symm.toLinearMap φ.symm.injective)
    (a' := la (MonoidHom.id _)) (c' := lc (MonoidHom.id _) (lam k V)), cm_id]
  · rfl
  · intro g x
    induction x using Projectivization.ind with
    | h v hv =>
      simp only [la_mk, Projectivization.map_mk]
      congr 1
      exact φ.symm_apply_apply _
  · intro g x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk, lc_mk _ hl, lc_mk _ lam_homog]
      congr 2
      exact φ.symm_apply_apply _
  · intro y
    rw [Nat.card_eq_one_iff_exists.2, Nat.cast_one]
    refine ⟨⟨Projectivization.map φ.toLinearMap φ.injective y, ?_⟩, fun x => Subtype.ext ?_⟩
    · induction y using Projectivization.ind with
      | h v hv => simp [Projectivization.map_mk]
    · obtain ⟨x, rfl⟩ := x
      induction x using Projectivization.ind with
      | h v hv => simp [Projectivization.map_mk]
private theorem theta_one [Finite k] {m : ℕ} {t : Ch A kˣ (m + 1) →ₗ[A] A} (ht : ∀ z, Bd z → t z = 0)
    {z : Ch A kˣ (m + 1)} (hz : Cyc z) : theta k t k (cm A (scal k) (m + 1) z) = t z := by
  classical
  have hl : Homog fun v : k => if hv : v = 0 then (1 : kˣ) else Units.mk0 v hv := fun u v hv => by
    have huv : u • v ≠ 0 := (smul_ne_zero_iff_ne u).2 hv
    simp only [dif_neg hv, dif_neg huv]
    ext; simp [Units.smul_def]
  rw [theta_cm ht _ hl hz, tr_pull (MonoidHom.id _) (fun _ => ()) (a := la (scal k)) (a' := fun _ _ => ()) (c' := fun g _ => g)
    (fun _ _ => rfl), cm_id]
  · congr 1
    refine LinearMap.congr_fun (ext1 (f := tr A (fun (_ : kˣ) (_ : Unit) => ()) (fun g _ => g) (m + 1))
      (f' := LinearMap.id) fun g => ?_) z
    rw [tr_single, Fintype.sum_unique]; rfl
  · intro g x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [lc_mk _ hl, ← map_inv, show scal k g⁻¹ v = g⁻¹ • v from rfl]
      have e := hl g⁻¹ v hv
      simp only at e
      rw [e, div_mul_cancel_right, inv_inv]
      rfl
  · intro y
    rw [Nat.card_eq_one_iff_exists.2, Nat.cast_one]
    refine ⟨⟨Projectivization.mk k 1 one_ne_zero, rfl⟩, fun x => Subtype.ext ?_⟩
    obtain ⟨x, -⟩ := x
    induction x using Projectivization.ind with
    | h v hv => exact (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨v, by simp⟩
private theorem projection_smul_invariant (u : kˣ) (v : V × W) (hv : v ≠ 0) (huv : u • v ≠ 0) :
    pr0 (k := k) (u • v) huv = pr0 v hv := by
  unfold pr0
  by_cases h : v.1 = 0
  · rw [dif_pos h, dif_pos (by simp [h])]
    exact congrArg _ ((Projectivization.mk_eq_mk_iff k _ _ _ _).2 ⟨u, rfl⟩)
  · rw [dif_neg h, dif_neg (show ¬(u • v).1 = 0 from (smul_ne_zero_iff_ne u).2 h)]
    exact congrArg _ ((Projectivization.mk_eq_mk_iff k _ _ _ _).2 ⟨u, rfl⟩)
private theorem pr_mk (v : V × W) (hv : v ≠ 0) : pr (Projectivization.mk k v hv) = pr0 v hv := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  rw [← projection_smul_invariant u v hv ((smul_ne_zero_iff_ne u).2 hv), pr]
  congr 1
  exact hu.symm
private theorem pr_inl {v : V × W} (hv : v ≠ 0) (h : v.1 ≠ 0) :
    pr (Projectivization.mk k v hv) = Sum.inl (Projectivization.mk k v.1 h) := by rw [pr_mk, pr0, dif_neg h]
private theorem pr_inr {v : V × W} (hv : v ≠ 0) (h : v.1 = 0) (h2 : v.2 ≠ 0) :
    pr (Projectivization.mk k v hv) = Sum.inr (Projectivization.mk k v.2 h2) := by rw [pr_mk, pr0, dif_pos h]
private theorem card_inl (v : V) (hv : v ≠ 0) :
    Nat.card {x : ℙ k (V × W) // pr x = Sum.inl (Projectivization.mk k v hv)} = Nat.card W := by
  have h0 : ∀ w : W, (v, w) ≠ 0 := fun w h => hv (congrArg Prod.fst h)
  refine (Nat.card_eq_of_bijective (fun w => ⟨Projectivization.mk k (v, w) (h0 w), pr_inl _ hv⟩) ⟨?_, ?_⟩).symm
  · intro w w' h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).1 (congrArg Subtype.val h)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
    have : a = 1 := smul_left_injective k hv (h1.trans (one_smul k v).symm)
    simpa [this] using h2.symm
  · rintro ⟨x, hx⟩
    induction x using Projectivization.ind with
    | h y hy =>
      by_cases h : y.1 = 0
      · rw [pr_inr hy h fun h2 => hy (Prod.ext h h2)] at hx
        cases hx
      · rw [pr_inl hy h] at hx
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 (Sum.inl_injective hx).symm
        exact ⟨u • y.2, Subtype.ext ((Projectivization.mk_eq_mk_iff k _ _ _ _).2 ⟨u, Prod.ext hu rfl⟩)⟩
private theorem card_inr (w : W) (hw : w ≠ 0) :
    Nat.card {x : ℙ k (V × W) // pr x = Sum.inr (Projectivization.mk k w hw)} = 1 := by
  have h0 : ((0 : V), w) ≠ 0 := fun h => hw (congrArg Prod.snd h)
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨Projectivization.mk k (0, w) h0, pr_inr _ rfl hw⟩, ?_⟩
  rintro ⟨x, hx⟩
  induction x using Projectivization.ind with
  | h y hy =>
    by_cases h : y.1 = 0
    · rw [pr_inr hy h fun h2 => hy (Prod.ext h h2)] at hx
      obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 (Sum.inr_injective hx)
      exact Subtype.ext ((Projectivization.mk_eq_mk_iff k _ _ _ _).2 ⟨u, Prod.ext (by simp [h]) hu⟩)
    · rw [pr_inl hy h] at hx
      cases hx
private theorem theta_add [Finite k] [Finite V] [Finite W] (hk : (Nat.card k : A) = 1) {m : ℕ}
    {t : Ch A kˣ (m + 1) →ₗ[A] A} (ht : ∀ z, Bd z → t z = 0)
    (ρ : G →* (V ≃ₗ[k] V)) (σ : G →* (W ≃ₗ[k] W)) {z : Ch A G (m + 1)} (hz : Cyc z) :
    theta k t (V × W) (cm A (sumRep ρ σ) (m + 1) z) =
      theta k t V (cm A ρ (m + 1) z) + theta k t W (cm A σ (m + 1) z) := by
  classical
  have hl : Homog fun y : V × W => if y.1 = 0 then lam k W y.2 else lam k V y.1 := fun u y hy => by
    by_cases h : y.1 = 0
    · simp only [if_pos h, if_pos (show (u • y).1 = 0 by simp [h])]
      exact lam_homog _ _ fun h2 => hy (Prod.ext h h2)
    · simp only [if_neg h, if_neg (show ¬(u • y).1 = 0 from (smul_ne_zero_iff_ne u).2 h)]
      exact lam_homog _ _ h
  have hs : ∀ g (y : V × W), (sumRep ρ σ g)⁻¹ y = ((ρ g)⁻¹ y.1, (σ g)⁻¹ y.2) := fun g y => rfl
  rw [theta_cm ht _ hl hz, theta_cm ht _ lam_homog hz, theta_cm ht _ lam_homog hz, ← map_add, ← tr_sum,
    tr_pull (MonoidHom.id _) pr (a' := fun g => Sum.map (la ρ g) (la σ g))
      (c' := fun g => Sum.elim (lc ρ (lam k V) g) (lc σ (lam k W) g)), cm_id]
  · intro g x
    induction x using Projectivization.ind with
    | h y hy =>
      by_cases h : y.1 = 0
      · have h2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext h h2)
        rw [la_mk, pr_inr hy h h2, pr_inr _ (by simp [hs, h]) (ne0 (σ g)⁻¹ h2)]
        rfl
      · rw [la_mk, pr_inl hy h, pr_inl _ (ne0 (ρ g)⁻¹ h)]
        rfl
  · intro g x
    induction x using Projectivization.ind with
    | h y hy =>
      by_cases h : y.1 = 0
      · have h2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext h h2)
        rw [lc_mk _ hl, pr_inr hy h h2, Sum.elim_inr, lc_mk _ lam_homog, hs]
        simp [h]
      · rw [lc_mk _ hl, pr_inl hy h, Sum.elim_inl, lc_mk _ lam_homog, hs]
        simp [h]
  · rintro (y | y)
    · induction y using Projectivization.ind with
      | h v hv => rw [card_inl, Module.natCard_eq_pow_finrank (K := k), Nat.cast_pow, hk, one_pow]
    · induction y using Projectivization.ind with
      | h v hv => rw [card_inr, Nat.cast_one]
private theorem main : STrans := fun k _ _ A _ hk m t ht =>
  ⟨theta k t, ⟨fun V _ _ _ z hz => ht _ ((isCoc _ lam_homog).tr_Bd hz), fun V W _ _ _ _ _ _ φ z hz => theta_iso ht φ hz,
    fun G V W _ _ _ _ _ _ _ ρ σ z hz => theta_add hk ht ρ σ hz⟩, fun z hz => theta_one ht hz⟩
end Lines
end UpperTheory.V.ZK.Trans
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace UpperTheory.V.ZK
theorem _root_.solution :
    UpperTheory.V.ZK.STrans :=
  UpperTheory.V.ZK.Trans.main
end UpperTheory.V.ZK
