-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.rk_fil_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:39:36.624364+00:00
-- url     : https://prove2.me/submissions/03dfe144-1f4e-4084-a5c2-a436aa9ee1a7

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_c2.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkDcrisLSumZero
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Theorems.hex_99.hex_cb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fil_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_64.hex_76.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_mapVB_mulVB
import Theorems.hex_77.hex_b9.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_mem_DcrisL
import Theorems.hex_96.hex_22.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_mulVB_FilCris
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
set_option linter.unusedVariables false
noncomputable section
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open Formalism.BasicNotions
section Jmp
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
private theorem mulVB_add {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V]
    [IsScalarTower Qp LL V] (c c' : K₀) (x : V ⊗[Qp] B) :
    mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (c + c') x =
      mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x +
        mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c' x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w b => simp [mulVB, add_mul, TensorProduct.tmul_add]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
private theorem mulVB_smul {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V]
    [IsScalarTower Qp LL V] (q : Qp) (c : K₀) (x : V ⊗[Qp] B) :
    mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (q • c) x =
      q • mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x := by
  have hq : algebraMap K₀ B (q • c) = q • algebraMap K₀ B c := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply Qp K₀ B q, Algebra.smul_def]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w b =>
    simp only [mulVB, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
      LinearMap.mulLeft_apply, hq, smul_mul_assoc, TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
private theorem mulVB_mul {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V]
    [IsScalarTower Qp LL V] (d c : K₀) (x : V ⊗[Qp] B) :
    mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) d
        (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x) =
      mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (d * c) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w b => simp [mulVB, map_mul, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
private theorem exists_linear_tensor_action_mulVB {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V]
    [IsScalarTower Qp LL V] (x : V ⊗[Qp] B) :
    ∃ A : LL ⊗[Qp] K₀ →ₗ[LL] V ⊗[Qp] B, ∀ (l : LL) (c : K₀),
      A (l ⊗ₜ c) = l • mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x := by
  let φ : K₀ →ₗ[Qp] V ⊗[Qp] B :=
    { toFun := fun c => mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x
      map_add' := fun c c' => mulVB_add c c' x
      map_smul' := fun q c => mulVB_smul q c x }
  exact ⟨TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton LL _ φ),
    fun l c => by simp [φ]⟩
private theorem exists_emb_idempotent_projection (i : ZMod n) :
    ∃ (e : LL ⊗[Qp] K₀) (Li : LL ⊗[Qp] K₀ →ₗ[LL] LL),
      (∀ (l : LL) (c : K₀), Li (l ⊗ₜ c) = l * W.emb i c) ∧ Li e = 1 ∧
      ∀ d : K₀, (1 ⊗ₜ[Qp] d) * e = W.emb i d • e := by
  haveI := PD.finK₀
  classical
  obtain ⟨L, hL⟩ : ∃ L : ZMod n → (LL ⊗[Qp] K₀ →ₐ[LL] LL),
      ∀ k (l : LL) (c : K₀), L k (l ⊗ₜ c) = l * W.emb k c :=
    ⟨fun k => Algebra.TensorProduct.lift (Algebra.ofId LL LL) (W.emb k)
      (fun _ _ => Commute.all _ _), fun k l c => by simp⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : LL ⊗[Qp] K₀ →ₗ[LL] (ZMod n → LL), ∀ z k, Θ z k = L k z :=
    ⟨LinearMap.pi (fun k => (L k).toLinearMap), fun _ _ => rfl⟩
  have hind : ∀ g : ZMod n → LL, (∀ c : K₀, ∑ k, W.emb k c * g k = 0) → ∀ k, g k = 0 := by
    intro g hg
    have hli := (linearIndependent_monoidHom K₀ LL).comp
      (fun k => ((W.emb k : K₀ →+* LL) : K₀ →* LL)) (by
        intro k k' h
        apply W.emb_bij.1
        ext c
        exact DFunLike.congr_fun h c)
    refine Fintype.linearIndependent_iff.1 hli g ?_
    funext c
    simpa [Finset.sum_apply, mul_comm] using hg c
  have hsurj : Function.Surjective Θ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hf0
    have hg := hind (fun k => f (fun j => if k = j then 1 else 0)) (by
      intro c
      have hmem : Θ (1 ⊗ₜ c) ∈ LinearMap.ker f := hle (LinearMap.mem_range_self _ _)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at hmem
      simpa [hΘ, hL] using hmem)
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    simp [hg]
  have hrank : Module.finrank LL (LL ⊗[Qp] K₀) = Module.finrank LL (ZMod n → LL) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ZMod.card]
    exact W.n_eq.symm
  have hinj : Function.Injective Θ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj
  obtain ⟨e, he⟩ := hsurj (fun k => if k = i then 1 else 0)
  have hek : ∀ k, L k e = if k = i then 1 else 0 := fun k => by rw [← hΘ, he]
  refine ⟨e, (L i).toLinearMap, fun l c => hL i l c, by simpa using hek i, fun d => hinj ?_⟩
  funext k
  rw [hΘ, hΘ, map_mul, map_smul, hL, hek, one_mul]
  by_cases h : k = i
  · subst h; simp
  · simp [h]
end Jmp
end Formalism.MainNotions.N.Pv.LocalLengthBound
end
end

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hK : Function.Bijective (algebraMap K₀ K)) (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL)
    (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL) (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (h1 : IsCrys PD T₁.ρ) (h2 : IsCrys PD T₂.ρ)
    (hon : F.Onto) (i : ZMod n) (a : ℤ) :
    (FilCris PD T₁.ρ a ⊓ DcrisL PD T₁.ρ (W.emb i)).map (Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL F.f) =
      FilCris PD T₂.ρ a ⊓ DcrisL PD T₂.ρ (W.emb i) := by
  obtain ⟨hF, -⟩ := rk_fil_map hK hE hC F h1 h2 hon a
  obtain ⟨e, Li, hLi, hLe, he⟩ := exists_emb_idempotent_projection W i
  have hFD : ∀ (T : LocLat G Qp LL O) (b : ℤ), FilCris PD T.ρ b ≤ Dcris PD T.ρ := by
    intro T b
    unfold FilCris
    exact inf_le_left
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzF, hzL⟩ := Submodule.mem_inf.1 hz
    rw [rk_mem_DcrisL] at hzL
    have hz2 : Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL F.f z ∈ FilCris PD T₂.ρ a := by
      rw [← hF]; exact Submodule.mem_map_of_mem hzF
    refine Submodule.mem_inf.2 ⟨hz2, ?_⟩
    rw [rk_mem_DcrisL]
    refine ⟨hFD T₂ a hz2, fun d => ?_⟩
    rw [← rk_mapVB_mulVB, hzL.2 d, map_smul]
  · intro y hy
    obtain ⟨hyF, hyL⟩ := Submodule.mem_inf.1 hy
    rw [rk_mem_DcrisL] at hyL
    rw [← hF] at hyF
    obtain ⟨x, hx, rfl⟩ := hyF
    obtain ⟨A₁, hA₁⟩ := exists_linear_tensor_action_mulVB (LL := LL) (K₀ := K₀) (B := B) x
    obtain ⟨A₂, hA₂⟩ := exists_linear_tensor_action_mulVB (LL := LL) (K₀ := K₀) (B := B) (Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL F.f x)
    have hmap : ∀ z, Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL F.f (A₁ z) = A₂ z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul l c => rw [hA₁, hA₂, map_smul, rk_mapVB_mulVB]
      | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']
    have hA₂e : ∀ z, A₂ z = Li z • Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL F.f x := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul l c => rw [hA₂, hLi, hyL.2 c, smul_smul]
      | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_smul]
    have hmulA : ∀ (d : K₀) z, mulVB (K₀ := K₀) (B := B) (LL := LL) d (A₁ z) = A₁ ((1 ⊗ₜ d) * z) := by
      intro d z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul l c =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hA₁, hA₁, map_smul, mulVB_mul]
      | add z z' hz hz' => rw [map_add, map_add, hz, hz', mul_add, map_add]
    have hFA : ∀ z, A₁ z ∈ FilCris PD T₁.ρ a := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul l c => rw [hA₁]; exact Submodule.smul_mem _ _ (rk_mulVB_FilCris (PD := PD) (ρ := T₁.ρ) c a hx)
      | add z z' hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
    refine ⟨A₁ e, Submodule.mem_inf.2 ⟨hFA e, ?_⟩, ?_⟩
    · rw [rk_mem_DcrisL]
      refine ⟨hFD T₁ a (hFA e), fun d => ?_⟩
      rw [hmulA, he, map_smul]
    · rw [hmap, hA₂e, hLe, one_smul]
end Formalism.MainNotions.N.Pv.LocalLengthBound
