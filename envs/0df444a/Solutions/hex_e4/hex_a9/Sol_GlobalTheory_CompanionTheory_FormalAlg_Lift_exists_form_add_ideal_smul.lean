-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_form_add_ideal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:00:42.771235+00:00
-- url     : https://prove2.me/submissions/7c8cd22a-82af-4d9c-a9df-aeea9a1dcf21

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
import Theorems.hex_08.hex_b0.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_form_chart
import Theorems.hex_3a.hex_5c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_form_step
import Theorems.hex_2d.hex_f9.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_cst_comp_specMap
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_f6.hex_8d.Thm_GlobalTheory_AffineThickening_rs_rs
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_a5.hex_b5.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_mulT_bijective_of_inverse
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left) (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e))) (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen) (d : ℕ) (m : ℕ) (s : Fin (m + 1) → LB.Sec (pw (N 0) (d : ℤ))) (hs : VeryAmpleBy (Y 0).hom (pw (N 0) (d : ℤ)) s) (D : ∀ e, Finset (Fin (m + 1)) → (Y e).left.Opens) (hD0 : ∀ S, D 0 S = ⨅ i ∈ S, nonzeroLocus (s i)) (hDβ : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S) (hDm : ∀ e (S S' : Finset (Fin (m + 1))), S ⊆ S' → D e S' ≤ D e S) (hDi : ∀ e S j, D e (insert j S) = D e S ⊓ D e {j}) (hDc : ∀ e, ⨆ i, D e {i} = ⊤) (hDa : ∀ e S, S.Nonempty → IsAffineOpen (D e S)) (sh : ∀ e (j : Fin (m + 1)) (S : Finset (Fin (m + 1))), SecOn (pw (N e) (d : ℤ)) (D e S)) (hsh0 : ∀ j S, S.Nonempty → sh 0 j S = GlobalTheory.LB.ofSec (s j) (D 0 S)) (hshp : ∀ e j S, S.Nonempty → red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) (d : ℤ) e S (SecOnR.of _ _ _ (sh (e + 1) j S)) = SecOnR.of _ _ _ (sh e j S)) (hshu : ∀ e i S, i ∈ S → ∃ y : SecOn (pw (N e) (-(d : ℤ))) (D e S), secMulOn rfl (sh e i S) y = oneOn (N e) (add_neg_cancel (d : ℤ)) (D e S)) (hc : ∀ e S, OperatorsCommute (ι := Fin (m + 1)) (R := R) (A := fun t => Tm I Y N D (d : ℤ) e t S) fun j t => mulT I Y N D (d : ℤ) e t S (sh e j S)) (e : ℕ) (i : Fin (m + 1)) (t : ℤ) (a : Tm I Y N D (d : ℤ) e t {i}), ∃ (k : ℕ) (q : MvPolynomial (Fin (m + 1)) R) (t' : ℤ) (w : Tm I Y N D (d : ℤ) e t' {i}), w ∈ I • (⊤ : Submodule R (Tm I Y N D (d : ℤ) e t' {i})) ∧ (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) R) ^ k • GrSum.of (hc e {i}) t a = q • GrSum.of (hc e {i}) 0 (oneT I Y N D (d : ℤ) e {i}) + GrSum.of (hc e {i}) t' w := by
  intro R _ I Y β hβ N v hN d m s hs D hD0 hDβ hDm hDi hDc hDa sh hsh0 hshp hshu hc e i t a
  have hi : ({i} : Finset (Fin (m + 1))).Nonempty := Finset.singleton_nonempty i
  have key : ∀ (e : ℕ) (t : ℤ) (a : Tm I Y N D (d : ℤ) e t {i}), ∃ (k n : ℕ)
      (Q : MvPolynomial (Fin (m + 1)) R) (w : Tm I Y N D (d : ℤ) e (n : ℤ) {i}),
      Q.IsHomogeneous n ∧ (k : ℤ) + t = n ∧
      w ∈ I • (⊤ : Submodule R (Tm I Y N D (d : ℤ) e (n : ℤ) {i})) ∧
      (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) R) ^ k • GrSum.of (hc e {i}) t a =
        Q • GrSum.of (hc e {i}) 0 (oneT I Y N D (d : ℤ) e {i}) +
          GrSum.of (hc e {i}) (n : ℤ) w := by
    intro e
    induction e with
    | zero =>
      intro t a
      obtain ⟨haff, r, hr, hsurj⟩ := hs.2 i
      have hV : D 0 {i} = nonzeroLocus (s i) := by rw [hD0]; simp
      have hbij : ∀ t : ℤ, Function.Surjective (mulRight (a := (d : ℤ) * t)
          (c := (d : ℤ) * (t + 1)) (toR I Y 0) (by ring) (sh 0 i {i})) := fun t => by
        obtain ⟨y, hy⟩ := hshu 0 i {i} (Finset.mem_singleton_self i)
        exact (mulT_bijective_of_inverse R I Y β hβ N v hN (d : ℤ) (Fin (m + 1)) D 0 t {i} (sh 0 i {i}) y hy).2
      let r' : Fin (m + 1) → Γ((Y 0).left, D 0 {i}) := fun j => rs _ hV.le (r j)
      have hr' : ∀ j (k : (pw (N 0) (d : ℤ)).ι), GlobalTheory.LB.coord (sh 0 j {i}) k =
          rs _ (inf_le_left : D 0 {i} ⊓ (pw (N 0) (d : ℤ)).U k ≤ D 0 {i}) (r' j) *
            GlobalTheory.LB.coord (sh 0 i {i}) k := by
        intro j k
        have := congrArg (rs _ (inf_le_inf_right _ hV.le :
          D 0 {i} ⊓ (pw (N 0) (d : ℤ)).U k ≤ nonzeroLocus (s i) ⊓ (pw (N 0) (d : ℤ)).U k)) (hr j k)
        rw [map_mul, rs_rs, rs_rs, rs_rs] at this
        rw [hsh0 j _ hi, hsh0 i _ hi, GlobalTheory.LB.coord_ofSec, GlobalTheory.LB.coord_ofSec]
        simp only [r', rs_rs]
        exact this
      have hcomp : MvPolynomial.eval₂Hom (cst (toR I Y 0) (D 0 {i})) r' =
          ((rs _ hV.le).comp (MvPolynomial.eval₂Hom (cst (Y 0).hom (nonzeroLocus (s i))) r)).comp
            (MvPolynomial.map (Ideal.Quotient.mk (I ^ (0 + 1)))) := by
        apply MvPolynomial.ringHom_ext
        · intro x
          have h1 := RingHom.congr_fun (cst_comp_specMap (Y 0).hom
            (Ideal.Quotient.mk (I ^ (0 + 1))) (D 0 {i})) x
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, rs_cst]
          exact h1
        · intro j
          simp [r']
      have hs' : Function.Surjective (MvPolynomial.eval₂Hom (cst (toR I Y 0) (D 0 {i})) r') := by
        intro c
        obtain ⟨P₀, hP₀⟩ := hsurj (rs _ hV.ge c)
        obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective P₀
        refine ⟨P, ?_⟩
        rw [hcomp, RingHom.comp_apply, RingHom.comp_apply, hP₀, rs_rs, rs_self]
      obtain ⟨k, n, Q, hQ, hk, he⟩ := exists_form_chart (toR I Y 0) (d : ℤ) (hN 0).1
        (fun j => sh 0 j {i}) (hc 0 {i}) i hbij r' hr' hs' t a
      refine ⟨k, n, Q, 0, hQ, hk, zero_mem _, ?_⟩
      rw [map_zero, add_zero]
      exact he
    | succ e ih =>
      exact form_step R I Y β hβ N v hN (d : ℤ) D hDβ {i} (fun e => hDa e {i} hi)
        (fun e j => sh e j {i}) (fun e j => hshp e j {i} hi) (fun e => hc e {i}) i e ih
  obtain ⟨k, n, Q, w, -, -, hw, he⟩ := key e t a
  exact ⟨k, Q, n, w, hw, he⟩
end GlobalTheory.CompanionTheory.FormalAlg.Lift
