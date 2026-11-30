-- Prove2me | solution 1 for GlobalTheory.TopForm.isUnit_mk_of_formallyUnramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:55.658315+00:00
-- url     : https://prove2.me/submissions/76ebc552-2643-4643-9039-89112bd04f54

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_97.hex_31.Thm_GlobalTheory_TopForm_IsFreeGen_of_isBaseChange
import Theorems.hex_b5.hex_f2.Thm_GlobalTheory_TopForm_dForm_eq
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_TopForm_isBaseChange_exteriorPower
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open GlobalTheory.TopForm
open LB
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {D : ℕ}
namespace GlobalTheory.TopForm
theorem _root_.solution {k A : Type*} [CommRing k] [CommRing A] {α : k →+* A}
    {D : ℕ} {ω : Forms α D} (hω : IsFreeGen A ω) (f : Fin D → A) {J : A} (hJ : J • ω = dForm α f)
    (hu : ((Ideal.Quotient.mk (Ideal.span (Set.range f))).comp α).FormallyUnramified) :
    IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f)) J) := by
  classical
  let _ : Algebra k A := α.toAlgebra
  set I := Ideal.span (Set.range f) with hI
  have _ : Algebra.FormallyUnramified k (A ⧸ I) := RingHom.formallyUnramified_algebraMap.1 hu
  have hsurj : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  let v : Fin D → TensorProduct A (A ⧸ I) Ω[A⁄k] := fun i => TensorProduct.tmul A (1 : A ⧸ I) (KaehlerDifferential.D k A (f i))
  let S : Submodule (A ⧸ I) (TensorProduct A (A ⧸ I) Ω[A⁄k]) := Submodule.span (A ⧸ I) (Set.range v)
  have hmem : ∀ x ∈ I, TensorProduct.tmul A (1 : A ⧸ I) (KaehlerDifferential.D k A x) ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, TensorProduct.tmul_add]
      exact S.add_mem hx hy
    | smul a x hx' hx =>
      rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul]
      have h0 : x • (TensorProduct.tmul A (1 : A ⧸ I) (KaehlerDifferential.D k A a)) = 0 := by
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
          show algebraMap A (A ⧸ I) x = 0 from (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 hx', TensorProduct.zero_tmul]
      rw [h0, add_zero]
      exact S.smul_of_tower_mem a hx
  have hS : S = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨y, rfl⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k A (A ⧸ I) hsurj z).1
      (Subsingleton.elim _ _)
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    exact hmem x ((Ideal.Quotient.eq_zero_iff_mem (I := I)).1 (RingHom.mem_ker.1 hx))
  have hW : Submodule.span (A ⧸ I) {exteriorPower.ιMulti (A ⧸ I) D v} = ⊤ := by
    rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span (R := A ⧸ I) (n := D) (M := TensorProduct A (A ⧸ I) Ω[A⁄k]) (s := Set.range v) hS,
      Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    choose σ hσ using fun i => ha ⟨i, rfl⟩
    have ha' : a = v ∘ σ := funext fun i => (hσ i).symm
    subst ha'
    by_cases hinj : Function.Injective σ
    · let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
      have hp := (exteriorPower.ιMulti (A ⧸ I) D (M := TensorProduct A (A ⧸ I) Ω[A⁄k])).map_perm v e
      change exteriorPower.ιMulti (A ⧸ I) D (v ∘ ⇑e) ∈ _
      rw [hp, Units.smul_def]
      exact SetLike.mem_coe.2 (zsmul_mem (Submodule.mem_span_singleton_self _) _)
    · have hn : ¬ Function.Injective (v ∘ σ) := fun h => hinj h.of_comp
      rw [(exteriorPower.ιMulti (A ⧸ I) D).map_eq_zero_of_not_injective _ hn]
      exact SetLike.mem_coe.2 (Submodule.zero_mem _)
  let ψ := exteriorPowerMapOver (A ⧸ I) D (TensorProduct.mk A (A ⧸ I) Ω[A⁄k] 1)
  have hgen : IsFreeGen (A ⧸ I) (ψ ω) :=
    hω.of_isBaseChange (isBaseChange_exteriorPower (TensorProduct.isBaseChange A Ω[A⁄k] (A ⧸ I)) D)
  have hψJ : ψ (J • ω) = (Ideal.Quotient.mk I J) • ψ ω := by
    rw [map_smul, ← algebraMap_smul (A ⧸ I) J (ψ ω)]
    rfl
  have hψd : ψ (dForm α f) = exteriorPower.ιMulti (A ⧸ I) D v := by
    rw [dForm_eq]
    exact exteriorPowerMapOver_ιMulti (TensorProduct.mk A (A ⧸ I) Ω[A⁄k] 1) (fun i => dFun α (f i))
  have hmemω : ψ ω ∈ Submodule.span (A ⧸ I) {exteriorPower.ιMulti (A ⧸ I) D v} := hW ▸ Submodule.mem_top
  obtain ⟨c, hcoef⟩ := Submodule.mem_span_singleton.1 hmemω
  rw [← hψd, ← hJ, hψJ, smul_smul] at hcoef
  have h1 : c * Ideal.Quotient.mk I J = 1 := hgen.1 (hcoef.trans (one_smul _ _).symm)
  exact isUnit_iff_exists_inv.2 ⟨c, by rw [mul_comm]; exact h1⟩
end GlobalTheory.TopForm
