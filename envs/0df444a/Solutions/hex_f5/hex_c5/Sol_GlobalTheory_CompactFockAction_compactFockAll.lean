-- Prove2me | solution 1 for GlobalTheory.CompactFockAction.compactFockAll
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:40:13.109324+00:00
-- url     : https://prove2.me/submissions/e4c09a65-721a-4aa5-9816-4b9af9e2e386

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacterStatement
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_CompactFockAction_Jm_single
import Theorems.hex_d5.hex_b3.Thm_GlobalTheory_CompactFockAction_atPl_mem
import Theorems.hex_26.hex_91.Thm_GlobalTheory_CompactFockAction_card_sign
import Theorems.hex_4d.hex_9f.Thm_GlobalTheory_CompactFockAction_cart_comm
import Theorems.hex_3d.hex_ee.Thm_GlobalTheory_CompactFockAction_cart_isCartanInv
import Theorems.hex_fa.hex_96.Thm_GlobalTheory_CompactFockAction_detPlus_block
import Theorems.hex_10.hex_df.Thm_GlobalTheory_CompactFockAction_detPlus_conj
import Theorems.hex_3a.hex_f8.Thm_GlobalTheory_CompactFockAction_detPlus_one_one
import Theorems.hex_e4.hex_c5.Thm_GlobalTheory_CompactFockAction_det_eq_signBlockDeterminant_mul_of_isSignBlockMatrix
import Theorems.hex_3e.hex_94.Thm_GlobalTheory_CompactFockAction_exists_root_at
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_CompactFockAction_exp_twist_int
import Theorems.hex_dd.hex_01.Thm_GlobalTheory_CompactFockAction_fr_mul_inv
import Theorems.hex_52.hex_56.Thm_GlobalTheory_CompactFockAction_inv_mul_fr
import Theorems.hex_76.hex_ce.Thm_GlobalTheory_CompactFockAction_isBlock_of_mem
import Theorems.hex_4d.hex_ef.Thm_GlobalTheory_CompactFockAction_prod_bool
import Theorems.hex_4a.hex_66.Thm_GlobalTheory_CompactFockAction_signBlockDeterminant_mul_eq_one_of_mul_eq_one
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_CompactFockAction_unfr_mem
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_FiniteFock_pureTensorO_smul
import Theorems.hex_dd.hex_4e.Thm_GlobalTheory_FockBasis_unitMap_mul
import Theorems.hex_5e.hex_46.Thm_GlobalTheory_FockSubst_aPlus_add
import Theorems.hex_e5.hex_93.Thm_GlobalTheory_FockSubst_aPlus_comm
import Theorems.hex_6d.hex_8c.Thm_GlobalTheory_FockSubst_aPlus_dir_smul
import Theorems.hex_4f.hex_6b.Thm_GlobalTheory_FockSubst_aPlus_dir_sum
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_FockSubst_aPlus_smul
import Theorems.hex_52.hex_5d.Thm_GlobalTheory_FockSubst_aPlus_th
import Theorems.hex_30.hex_6f.Thm_GlobalTheory_FockSubst_pure_subst
import Theorems.hex_0a.hex_fe.Thm_GlobalTheory_OrientedHeis_compAt_mt_mul_inv
import Theorems.hex_ed.hex_be.Thm_GlobalTheory_OrientedHeis_om_pureTensorO
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_a2.hex_86.Thm_GlobalTheory_T_exists_unramifiedHeckeChar_halfExponent_restrict_quadratic
import Theorems.hex_24.hex_84.Thm_GlobalTheory_T_weilDatum_realPlaces_fockVacuum_character
import Theorems.hex_14.hex_5a.Thm_GlobalTheory_VacuumCharacter_hasInfExp_twist
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompactFockAction
variable {D : D7}
section Frames
variable {V : HSp D} (A : Fr V) (τ : D.what₂.Tau)
variable {τ} {h : Matrix (Fin V.rank) (Fin V.rank) ℂ}
theorem compAt_elt {θ : InfFam D} (hθ : IsInfFam θ) (hh : h ∈ Formalism.REAL.Kset (A.ε τ)) (ρ : D.what₂.Tau) :
    compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)) = (A.fr ρ)⁻¹ * atPl τ h ρ * A.fr ρ := by
  have hs := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ (unfr_mem A hh)
  unfold atPl
  split_ifs with e
  · rw [e]; exact hs.2.1
  · rw [Matrix.mul_one, inv_mul_fr]; exact hs.2.2 ρ e
end Frames
end GlobalTheory.CompactFockAction
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompactFockAction
variable {D : D7}
section Characters
variable {θ : InfFam D}
theorem exists_root_elt (hθ : IsInfFam θ) {V : HSp D} (A : Fr V) {τ : D.what₂.Tau}
    {h : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hh : h ∈ Formalism.REAL.Kset (A.ε τ)) :
    ∃ x, IsDetRoot V (A.elt θ τ h) x ∧ ∀ (ν : (AE D)ˣ →* Circle) (c : ℤ), HasInfExp D ν τ c →
      ((ν x : Circle) : ℂ) = h.det ^ c := by
  have hd : ∀ ρ, (compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h))).det = (atPl τ h ρ).det := fun ρ => by
    rw [compAt_elt A hθ hh, Matrix.det_mul_comm, ← Matrix.mul_assoc, fr_mul_inv, Matrix.one_mul]
  have hu : ‖h.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hh.1)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq h.det two_pos
  obtain ⟨x, hx, hv⟩ := exists_root_at hθ V (GlobalTheory.PointAtPlaceHom.atTau_mem V τ ((A.fr τ)⁻¹ * h * A.fr τ)) τ w
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, hw, hu]))
    (hw.trans ((hd τ).trans (by rw [atPl, if_pos rfl])).symm)
    fun ρ e => (hd ρ).trans (by rw [atPl, if_neg e, Matrix.det_one])
  refine ⟨x, hx, fun ν c hc => ?_⟩
  rw [hv ν c (2 * c) hc (by push_cast; rfl), ← hw, _root_.zpow_mul]
  simp
end Characters
end GlobalTheory.CompactFockAction
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompactFockAction
variable {D : D7}
section Fock
variable {V W : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (A : Fr V) (B : Fr W)
theorem pureTensorO_move (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {τ : D.what₂.Tau}
    {h : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hh : h ∈ Formalism.REAL.Kset (A.ε τ))
    {k : Matrix (Fin W.rank) (Fin W.rank) ℂ} (hk : k ∈ Formalism.REAL.Kset (B.ε τ)) {f : WO V W → ℂ}
    (hf : IsThetaFunO ψ V W f) (P : PolF D W.rank V.rank) :
    pureTensorO ψ θ V W A.cart B.cart (fun ρ => A.onb ρ * atPl τ h ρ) (fun ρ => B.onb ρ * atPl τ k ρ) f P =
      ptF ψ θ A B f (subst τ (A.ε τ) (B.ε τ) (h.map (starRingEnd ℂ)) k P) := by
  classical
  let c : FVar D W.rank V.rank → Fin W.rank × Fin V.rank → ℂ := fun v p =>
    if B.ε v.1 v.2.1 = A.ε v.1 v.2.2 then atPl τ k v.1 p.1 v.2.1 * star (atPl τ h v.1 p.2 v.2.2)
    else star (atPl τ k v.1 p.1 v.2.1 * star (atPl τ h v.1 p.2 v.2.2))
  have key : ∀ (v : FVar D W.rank V.rank) g, IsThetaFunO ψ V W g →
      aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) (fun ρ => A.onb ρ * atPl τ h ρ)
        (fun ρ => B.onb ρ * atPl τ k ρ) v g =
      ∑ p, c v p • aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) A.onb B.onb (v.1, p.1, p.2) g := by
    rintro ⟨ρ, i, j⟩ g hg
    simp only [aPlusAll]
    rw [GlobalTheory.FockBasis.unitMap_mul, GlobalTheory.FockSubst.aPlus_dir_sum hψ hθ ρ _ _ hg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [GlobalTheory.FockSubst.aPlus_dir_sum hψ hθ ρ _ _ hg]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [GlobalTheory.FockSubst.aPlus_dir_smul hψ hθ ρ _ _ hg _ _ (Jm_single A B ρ a b)]
    congr 1
    have hu := atPl_mem A hh ρ
    have hv := atPl_mem B hk ρ
    rw [Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 hu.1), Matrix.star_apply]
    simp only [c]
    by_cases h1 : B.ε ρ a = B.ε ρ i
    · by_cases h2 : A.ε ρ b = A.ε ρ j
      · rw [h1, h2]
        simp only [decide_eq_true_eq]
        rfl
      · simp [isBlock_of_mem hu b j h2]
    · simp [isBlock_of_mem hv a i h1]
  have hS := cart_isCartanInv A
  have hT := cart_isCartanInv B
  have e : MvPolynomial.aeval (fun v : FVar D W.rank V.rank =>
      ∑ p, c v p • (MvPolynomial.X (v.1, p.1, p.2) : PolF D W.rank V.rank)) =
      subst τ (A.ε τ) (B.ε τ) (h.map (starRingEnd ℂ)) k := by
    unfold subst
    congr 1
    funext ⟨ρ, i, j⟩
    by_cases hρ : ρ = τ
    · subst hρ
      simp only [c, atPl, if_true, Fintype.sum_prod_type, Matrix.map_apply]
      rfl
    · simp only [c, atPl, if_neg hρ]
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · rintro ⟨a, b⟩ _ hne
        by_cases h1 : a = i
        · have h2 : b ≠ j := fun h2 => hne (by rw [h1, h2])
          simp [Matrix.one_apply_ne h2]
        · simp [Matrix.one_apply_ne h1]
      · simp
  rw [← e]
  unfold ptF pureTensorO
  have hA : ∀ X Y i f, IsThetaFunO ψ V W f →
      IsThetaFunO ψ V W (aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i f) :=
    fun _ _ _ _ h => GlobalTheory.FockSubst.aPlus_th hψ hθ _ _ _ h
  have Aadd : ∀ X Y i f f', IsThetaFunO ψ V W f → IsThetaFunO ψ V W f' →
      aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i (f + f') =
      aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i f +
      aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i f' :=
    fun _ _ _ _ _ h h' => GlobalTheory.FockSubst.aPlus_add hψ hθ _ _ _ h h'
  have Asm : ∀ X Y i (a : ℂ) f, IsThetaFunO ψ V W f →
      aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i (a • f) =
      a • aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i f :=
    fun _ _ _ a _ h => GlobalTheory.FockSubst.aPlus_smul hψ hθ _ _ _ a h
  have Ac : ∀ X Y i j f, IsThetaFunO ψ V W f →
      aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i
        (aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y j f) =
      aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y j
        (aPlusAll (heisO ψ V W) θ (fun ρ => cplxO (A.cart ρ) (B.cart ρ)) X Y i f) :=
    fun _ _ i j _ h => GlobalTheory.FockSubst.aPlus_comm (sS := A.cart) (sT := B.cart) hψ hθ i.1 _ hS hT j.1 _ h
  exact GlobalTheory.FockSubst.pure_subst (P := IsThetaFunO ψ V W) (fun _ _ => GlobalTheory.OrientedHeis.theta_add)
    (fun a _ => GlobalTheory.OrientedHeis.theta_smul a) (hA _ _) (Ac _ _) (Aadd _ _) (Asm _ _) (hA _ _) (Ac _ _) (Aadd _ _)
    (Asm _ _) c (fun v p => (v.1, p.1, p.2)) key hf P
end Fock
end GlobalTheory.CompactFockAction
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompactFockAction
variable {D : D7}
theorem solution : ∀ D : D7, GlobalTheory.ChainFr.CompactFockAll D := by
  intro D V W A B θ ψ χS χT ω f τ aS aT hθ hW hS hT hf _
  obtain ⟨η, e1, e2, e3, e4⟩ := GlobalTheory.T.exists_unramifiedHeckeChar_halfExponent_restrict_quadratic D
  obtain ⟨cS, hcS⟩ := exp_twist_int hθ V hW.resS e3 hS (e2 τ)
  obtain ⟨cT, hcT⟩ := exp_twist_int hθ V hW.resT e3 hT (e2 τ)
  refine ⟨fun e => -cT - ((Finset.univ.filter fun i => B.ε τ i = e).card : ℕ),
    fun e => cS + ((Finset.univ.filter fun j => A.ε τ j = e).card : ℕ), fun j => ?_, fun i => ?_,
    fun h hh k hk P => ?_⟩
  · push_cast
    rw [card_sign, hcT, wtS]
    split_ifs <;> ring
  · push_cast
    rw [card_sign, hcS, wtT]
    split_ifs <;> ring
  obtain ⟨x, hx, hxv⟩ := exists_root_elt hθ A hh
  obtain ⟨y, hy, hyv⟩ := exists_root_elt hθ B hk
  have c1 : ∀ ρ, A.cart ρ * compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)) =
      compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)) * A.cart ρ := fun ρ => by
    rw [compAt_elt A hθ hh]; exact cart_comm A (atPl_mem A hh ρ)
  have c2 : ∀ ρ, B.cart ρ * compAt θ ρ (Formalism.L2.Theta.mt W (B.elt θ τ k)) =
      compAt θ ρ (Formalism.L2.Theta.mt W (B.elt θ τ k)) * B.cart ρ := fun ρ => by
    rw [compAt_elt B hθ hk]; exact cart_comm B (atPl_mem B hk ρ)
  have hvac := GlobalTheory.T.weilDatum_realPlaces_fockVacuum_character D ψ hW.std V W θ hθ χS χT ω η ⟨e1, e4, e3, e2⟩ hW A.cart B.cart (cart_isCartanInv A)
    (cart_isCartanInv B) (A.elt θ τ h) (GlobalTheory.PointAtPlaceHom.atTau_mem V τ _) (B.elt θ τ k)
    (GlobalTheory.PointAtPlaceHom.atTau_mem W τ _) c1 c2 x y hx hy f hf.1 hf.2
  have hmove := (GlobalTheory.OrientedHeis.om_pureTensorO D ψ θ V W χS χT ω hW hθ A.cart A.cart A.onb
    (fun ρ => A.onb ρ * atPl τ h ρ) B.cart B.cart B.onb (fun ρ => B.onb ρ * atPl τ k ρ) (A.elt θ τ h) (B.elt θ τ k)
    c1 c2
    (fun ρ => by rw [compAt_elt A hθ hh, Fr.onb, Matrix.mul_assoc, fr_mul_inv, Matrix.mul_one])
    (fun ρ => by rw [compAt_elt B hθ hk, Fr.onb, Matrix.mul_assoc, fr_mul_inv, Matrix.mul_one]) f hf.1 P).2
  refine hmove.trans ?_
  rw [hvac, GlobalTheory.FiniteFock.pureTensorO_smul, pureTensorO_move A B hW.std hθ hh hk hf.1]
  congr 1
  have hinv : ∀ ρ, compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)⁻¹) = (A.fr ρ)⁻¹ * (atPl τ h ρ)ᴴ * A.fr ρ := fun ρ => by
    have h1 := GlobalTheory.OrientedHeis.compAt_mt_mul_inv (θ := θ) ρ (A.elt θ τ h)
    rw [compAt_elt A hθ hh] at h1
    rw [← Matrix.inv_eq_right_inv h1]
    refine Matrix.inv_eq_right_inv ?_
    have h2 : atPl τ h ρ * (atPl τ h ρ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (atPl_mem A hh ρ).1
    calc _ = (A.fr ρ)⁻¹ * (atPl τ h ρ * (A.fr ρ * (A.fr ρ)⁻¹) * (atPl τ h ρ)ᴴ) * A.fr ρ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [fr_mul_inv, Matrix.mul_one, h2, Matrix.mul_one, inv_mul_fr]
  have hdp : ∀ ρ, detPlus (A.cart ρ) (B.cart ρ) (compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)⁻¹))
      (compAt θ ρ (Formalism.L2.Theta.mt W (B.elt θ τ k))) =
      detPlus (Formalism.REAL.Jm (A.ε ρ)) (Formalism.REAL.Jm (B.ε ρ)) (atPl τ h ρ)ᴴ (atPl τ k ρ) := fun ρ => by
    rw [hinv, compAt_elt B hθ hk]
    exact detPlus_conj (fr_mul_inv A ρ) (fr_mul_inv B ρ) _ _ _ _
  have bh := isBlock_of_mem hh
  have bk := isBlock_of_mem hk
  have bh' : IsBlock (A.ε τ) hᴴ := fun i j e => by rw [Matrix.conjTranspose_apply, bh j i e.symm, star_zero]
  have ih := fun e => signBlockDeterminant_mul_eq_one_of_mul_eq_one e bh (show h * hᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hh.1)
  have ik := fun e => signBlockDeterminant_mul_eq_one_of_mul_eq_one e bk (show k * kᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hk.1)
  simp only [hdp]
  rw [Finset.prod_eq_single τ (fun ρ _ e => by
      rw [atPl, atPl, if_neg e, if_neg e, Matrix.conjTranspose_one, detPlus_one_one]) (by simp),
    atPl, atPl, if_pos rfl, if_pos rfl, detPlus_block bh' bk, prod_bool _ fun e => signBlockDeterminant (A.ε τ) e hᴴ,
    prod_bool _ fun e => signBlockDeterminant (B.ε τ) e k, Circle.coe_mul, Circle.coe_inv,
    hxv _ cT (by rw [hcT]; exact hasInfExp_twist hT (e2 τ) _),
    hyv _ cS (by rw [hcS]; exact hasInfExp_twist hS (e2 τ) _), det_eq_signBlockDeterminant_mul_of_isSignBlockMatrix bh, det_eq_signBlockDeterminant_mul_of_isSignBlockMatrix bk,
    eq_inv_of_mul_eq_one_right (ih true), eq_inv_of_mul_eq_one_right (ih false)]
  have n1 := left_ne_zero_of_mul_eq_one (ih true)
  have n2 := left_ne_zero_of_mul_eq_one (ih false)
  have n3 := left_ne_zero_of_mul_eq_one (ik true)
  have n4 := left_ne_zero_of_mul_eq_one (ik false)
  simp only [zpow_sub₀ n1, zpow_sub₀ n2, zpow_add₀ n3, zpow_add₀ n4, mul_zpow, zpow_natCast, _root_.zpow_neg, inv_pow,
    mul_inv, div_eq_mul_inv]
  ring
