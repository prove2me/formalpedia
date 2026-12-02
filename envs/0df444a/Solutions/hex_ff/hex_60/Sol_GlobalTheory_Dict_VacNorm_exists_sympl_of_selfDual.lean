-- Prove2me | solution 1 for GlobalTheory.Dict.VacNorm.exists_sympl_of_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:29:37.333917+00:00
-- url     : https://prove2.me/submissions/014a400a-6a8a-4789-b191-5ea5f35fcb5c

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_37.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4c.hex_ef.Thm_GlobalTheory_IsSymplecticBasisOfType_apply_eq_sum
import Theorems.hex_0b.hex_9d.Thm_GlobalTheory_IsSymplecticBasis_apply_eq_sum
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_03.hex_4a.Thm_GlobalTheory_exists_isSymplecticBasis_of_finrank
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacNorm
namespace GlobalTheory.Dict.VacNorm
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {g : ℕ}
    (B : LinearMap.BilinForm ℚ V) (hB : ∀ u, B u u = 0) (hnd : B.Nondegenerate)
    (hV : Module.finrank ℚ V = 2 * g) (N : Submodule ℤ V) (hfg : N.FG)
    (hfull : ∀ v, ∃ k : ℤ, k ≠ 0 ∧ k • v ∈ N)
    (hN : ∀ x, x ∈ N ↔ ∀ y ∈ N, ∃ k : ℤ, B x y = k) :
    ∃ b : Fin g ⊕ Fin g → V, (∀ u, u ∈ N ↔ ∃ m : Fin g ⊕ Fin g → ℤ, u = ∑ j, m j • b j) ∧
      ∀ i j, B (b i) (b j) = -(omegaStd (Pi.single i 1) (Pi.single j 1) : ℤ) := by
  haveI : Module.Finite ℤ N := Module.Finite.iff_fg.2 hfg
  haveI : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  haveI : Module.Free ℤ N := inferInstance
  choose f hf using fun (x y : N) => (hN x).1 x.2 y y.2
  let ω : LinearMap.BilinForm ℤ N := LinearMap.mk₂ ℤ (fun x y => -f x y)
    (fun x x' y => by
      apply Int.cast_injective (α := ℚ); push_cast; simp only [← hf]; simp; ring)
    (fun k x y => by
      apply Int.cast_injective (α := ℚ); simp only [smul_eq_mul]; push_cast; simp only [← hf]; simp)
    (fun x y y' => by
      apply Int.cast_injective (α := ℚ); push_cast; simp only [← hf]; simp; ring)
    (fun k x y => by
      apply Int.cast_injective (α := ℚ); simp only [smul_eq_mul]; push_cast; simp only [← hf]; simp)
  have hω : ∀ x y : N, B x y = -(ω x y : ℤ) := fun x y => by simp [ω, hf]
  have halt : ω.IsAlt := fun x => by
    have := hω x x
    rw [hB] at this
    exact_mod_cast (neg_eq_zero.1 this.symm)
  let e := Module.finBasis ℤ N
  have hli : LinearIndependent ℚ (fun i => (e i : V)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (e.linearIndependent.map' N.subtype N.ker_subtype)
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range fun i => (e i : V)) := by
    intro v _
    obtain ⟨k, hk, hv⟩ := hfull v
    have h1 : k • v ∈ Submodule.span ℚ (Set.range fun i => (e i : V)) := by
      have := congrArg (Subtype.val) (e.sum_repr ⟨_, hv⟩)
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at this
      rw [← this]
      exact Submodule.sum_mem _ fun i _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
    have := Submodule.smul_mem _ (k : ℚ)⁻¹ h1
    rwa [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (Int.cast_ne_zero.2 hk)] at this
  let eQ := Module.Basis.mk hli hsp
  have hrk : Module.finrank ℤ N = 2 * g := by
    rw [← hV, Module.finrank_eq_card_basis eQ, Fintype.card_fin]
  have hbij : Function.Bijective ω := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      refine hnd.1 _ fun y => ?_
      obtain ⟨k, hk, hy⟩ := hfull y
      have := hω x ⟨_, hy⟩
      rw [hx] at this
      simpa [hk] using this
    · intro φ
      let ψ : V →ₗ[ℚ] ℚ := eQ.constr ℚ fun i => -(φ (e i) : ℚ)
      have hψ : ∀ y : N, ψ y = -(φ y : ℚ) := by
        intro y
        conv_lhs => rw [← e.sum_repr y]
        conv_rhs => rw [← e.sum_repr y]
        have : ∀ i, ψ (e i) = -(φ (e i) : ℚ) := fun i => by
          have := eQ.constr_basis ℚ (fun i => -(φ (e i) : ℚ)) i
          rwa [Module.Basis.mk_apply] at this
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, map_zsmul, this]
        simp
      let z := (B.toDual hnd).symm ψ
      have hz : ∀ y, B z y = ψ y := fun y => LinearMap.BilinForm.apply_toDual_symm_apply ψ y
      have hzN : z ∈ N := (hN z).2 fun y hy => ⟨-φ ⟨y, hy⟩, by rw [hz, hψ ⟨y, hy⟩]; simp⟩
      refine ⟨⟨z, hzN⟩, LinearMap.ext fun y => ?_⟩
      have := hω ⟨z, hzN⟩ y
      rw [hz, hψ] at this
      exact_mod_cast (neg_inj.1 this).symm
  obtain ⟨c, hc⟩ := exists_isSymplecticBasis_of_finrank halt hbij hrk
  refine ⟨fun j => c j, fun u => ⟨fun hu => ⟨c.repr ⟨u, hu⟩, ?_⟩, ?_⟩, fun i j => ?_⟩
  · have := congrArg (Subtype.val) (c.sum_repr ⟨_, hu⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at this
    exact this.symm
  · rintro ⟨m, rfl⟩
    exact Submodule.sum_mem _ fun j _ => N.smul_mem _ (c j).2
  · rw [hω, hc.apply_eq_sum halt, omegaStd]
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
end GlobalTheory.Dict.VacNorm
