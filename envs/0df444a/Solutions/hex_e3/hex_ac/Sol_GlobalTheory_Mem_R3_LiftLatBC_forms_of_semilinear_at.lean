-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LiftLatBC.forms_of_semilinear_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:32:08.533963+00:00
-- url     : https://prove2.me/submissions/376bd7cc-6524-4a5b-998f-0522f8b66721

import Mathlib
import Definitions.hex_98.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsOfSemilinear
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChangeAt
import Definitions.hex_3c.hex_d4.Def_Development_AutomorphicArithmetic_SemilinearForms_LiftMatAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_01.hex_8d.Thm_GlobalTheory_Mem_R3_DefLatBC_csum_coords
import Theorems.hex_0b.hex_39.Thm_GlobalTheory_Mem_R3_DefLatBC_mem_nabLat_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftLatBC
open GlobalTheory.Mem.R3.DefLatBC
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}
namespace GlobalTheory.Mem.R3.LiftLatBC
theorem _root_.solution (φ : K →+* K') (e : G ≃* G') (B : BlockDat K G Pl0) (B' : BlockDat K' G' Pl0')
    (Z : Submodule K B.S.Forms) (Z' : Submodule K' B'.S.Forms) (L : B.S.Forms →+ B'.S.Forms)
    (hsm : ∀ (a : K) (f : B.S.Forms), L (a • f) = φ a • L f)
    (hli : LinearIndependent K' (fun k => L (B.S.basis k)))
    (hsp : ⊤ ≤ Submodule.span K' (Set.range fun k => L (B.S.basis k)))
    (hcs : ∀ f g : B.S.Forms, B'.S.csum (L f : B'.S.Cl → B'.S.V) (L g) = φ (B.S.csum f g))
    (hact : ∀ (g : G) (f : B.S.Forms), B'.r (e g) (L f) = L (B.r g f))
    (hnab : ∀ f' : B'.S.Forms, (∀ c, (f' : B'.S.Cl → B'.S.V) c ∈ B'.S.Nab c) ↔
      f' ∈ Submodule.span (𝓞 K') (L '' {f : B.S.Forms | ∀ c, (f : B.S.Cl → B.S.V) c ∈ B.S.Nab c}))
    (hZ : Z' = Submodule.span K' (L '' (Z : Set B.S.Forms))) :
    ∃ C : Matrix (Fin B'.S.dim) (Fin B.S.dim) K', (∀ f, GlobalTheory.Mem.R3.LiftLatBC.bcF φ B B' C f = L f) ∧ Function.Bijective C.mulVec ∧
      Cᴴ * B'.S.H * C = B.S.H.map φ ∧
      (∀ g : G, B'.S.actMat B'.r (e g) * C = C * (B.S.actMat B.r g).map φ) ∧
      B'.S.nabLat = Submodule.span (𝓞 K') ((fun x : Fin B.S.dim → K => C *ᵥ (fun k => φ (x k))) '' (B.S.nabLat : Set (Fin B.S.dim → K))) ∧
      B'.coord Z' = Submodule.span K' ((fun x : Fin B.S.dim → K => C *ᵥ (fun k => φ (x k))) '' (B.coord Z : Set (Fin B.S.dim → K))) := by
  classical
  let v : Fin B.S.dim → B'.S.Forms := fun k => L (B.S.basis k)
  let bv : Basis (Fin B.S.dim) K' B'.S.Forms := Basis.mk hli hsp
  have hbv : ∀ k, bv k = L (B.S.basis k) := fun k => Basis.mk_apply hli hsp k
  let C : Matrix (Fin B'.S.dim) (Fin B.S.dim) K' := B'.S.basis.toMatrix v
  have hCe : ∀ a i, C a i = B'.S.basis.equivFun (L (B.S.basis i)) a := by
    intro a i
    simp [C, v, Basis.toMatrix_apply]
  have hC : ∀ x, C *ᵥ x = B'.S.basis.equivFun (bv.equivFun.symm x) := by
    intro x
    ext i
    simp only [Matrix.mulVec, dotProduct, hCe, Basis.equivFun_symm_apply, hbv, map_sum, map_smul,
      Basis.equivFun_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hL : ∀ f, L f = bv.equivFun.symm (fun k => φ (B.S.basis.equivFun f k)) := by
    intro f
    conv_lhs => rw [← B.S.basis.sum_equivFun f]
    rw [map_sum, Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsm, hbv]
  have hψ : ∀ x : Fin B.S.dim → K, C *ᵥ (fun k => φ (x k)) =
      B'.S.basis.equivFun (L (B.S.basis.equivFun.symm x)) := by
    intro x
    simp only [hL, LinearEquiv.apply_symm_apply, hC]
  have hbc : ∀ f, GlobalTheory.Mem.R3.LiftLatBC.bcF φ B B' C f = L f := by
    intro f
    simp only [GlobalTheory.Mem.R3.LiftLatBC.bcF]
    rw [hC, LinearEquiv.symm_apply_apply, hL]
  have hbij : Function.Bijective C.mulVec := by
    have he : C.mulVec = ⇑(bv.equivFun.symm.trans B'.S.basis.equivFun) := funext fun x => by
      rw [hC]
      rfl
    rw [he]
    exact LinearEquiv.bijective _
  have hH : Cᴴ * B'.S.H * C = B.S.H.map φ := by
    ext i j
    have h1 := csum_coords B'.S (B'.S.basis.equivFun (L (B.S.basis i)))
      (B'.S.basis.equivFun (L (B.S.basis j)))
    simp only [LinearEquiv.symm_apply_apply, hcs] at h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Formalism.L2.DIV.CSD.H,
      Matrix.of_apply, hCe]
    rw [h1]
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  have hrep : ∀ (T : Module.End K B.S.Forms) (f : B.S.Forms),
      LinearMap.toMatrix B.S.basis B.S.basis T *ᵥ B.S.basis.equivFun f = B.S.basis.equivFun (T f) :=
    fun T f => LinearMap.toMatrix_mulVec_repr _ _ _ _
  have hrep' : ∀ (T : Module.End K' B'.S.Forms) (f : B'.S.Forms),
      LinearMap.toMatrix B'.S.basis B'.S.basis T *ᵥ B'.S.basis.equivFun f = B'.S.basis.equivFun (T f) :=
    fun T f => LinearMap.toMatrix_mulVec_repr _ _ _ _
  have hact' : ∀ g : G, B'.S.actMat B'.r (e g) * C = C * (B.S.actMat B.r g).map φ := by
    intro g
    apply Matrix.ext_of_mulVec_single
    intro k
    have hs : (Pi.single k 1 : Fin B.S.dim → K') = fun j => φ ((Pi.single k 1 : Fin B.S.dim → K) j) := by
      funext j
      by_cases h : j = k <;> simp [Pi.single_apply, h]
    have hk : (Pi.single k 1 : Fin B.S.dim → K) = B.S.basis.equivFun (B.S.basis k) := by
      funext j
      rw [Basis.equivFun_self, Pi.single_apply]
      by_cases h : j = k
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hs]
    have hm : (B.S.actMat B.r g).map φ *ᵥ (fun j => φ ((Pi.single k 1 : Fin B.S.dim → K) j)) =
        fun i => φ (((B.S.actMat B.r g) *ᵥ Pi.single k 1) i) := by
      funext i
      exact (RingHom.map_mulVec φ _ _ i).symm
    rw [hm, hψ, hψ, hk]
    simp only [Formalism.L2.DIV.CSD.actMat, hrep, hrep', LinearEquiv.symm_apply_apply, hact]
  have hnab' : B'.S.nabLat = Submodule.span (𝓞 K')
      ((fun x : Fin B.S.dim → K => C *ᵥ (fun k => φ (x k))) '' (B.S.nabLat : Set (Fin B.S.dim → K))) := by
    have hset : (fun x : Fin B.S.dim → K => C *ᵥ (fun k => φ (x k))) '' (B.S.nabLat : Set (Fin B.S.dim → K)) =
        (fun f => B'.S.basis.equivFun (L f)) '' {f : B.S.Forms | ∀ c, (f : B.S.Cl → B.S.V) c ∈ B.S.Nab c} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨B.S.basis.equivFun.symm x, (mem_nabLat_iff B.S x).mp hx, (hψ x).symm⟩
      · rintro ⟨f, hf, rfl⟩
        refine ⟨B.S.basis.equivFun f, (mem_nabLat_iff B.S _).mpr (by simpa using hf), ?_⟩
        simp only [hψ, LinearEquiv.symm_apply_apply]
    rw [hset]
    ext y
    rw [mem_nabLat_iff, hnab (B'.S.basis.equivFun.symm y)]
    let E := B'.S.basis.equivFun.restrictScalars (𝓞 K')
    have hE : (fun f => B'.S.basis.equivFun (L f)) '' {f : B.S.Forms | ∀ c, (f : B.S.Cl → B.S.V) c ∈ B.S.Nab c} =
        (E : B'.S.Forms →ₗ[𝓞 K'] (Fin B'.S.dim → K')) '' (L '' {f : B.S.Forms | ∀ c, (f : B.S.Cl → B.S.V) c ∈ B.S.Nab c}) := by
      rw [Set.image_image]
      rfl
    rw [hE, ← Submodule.map_span, Submodule.mem_map_equiv]
    exact Iff.rfl
  have hcoord : B'.coord Z' = Submodule.span K'
      ((fun x : Fin B.S.dim → K => C *ᵥ (fun k => φ (x k))) '' (B.coord Z : Set (Fin B.S.dim → K))) := by
    rw [hZ]
    simp only [Formalism.L2.DIV.BlockDat.coord, Submodule.map_span, Submodule.map_coe, LinearEquiv.coe_coe]
    congr 1
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun f _ => ?_
    rw [hψ, LinearEquiv.symm_apply_apply]
  exact ⟨C, hbc, hbij, hH, hact', hnab', hcoord⟩
end GlobalTheory.Mem.R3.LiftLatBC
