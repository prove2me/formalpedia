-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:23:35.010713+00:00
-- url     : https://prove2.me/submissions/a1783f9b-9309-4b1b-95bc-9076a2431e5d

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_0f.hex_a0.Thm_PositivityTheory_Xgn_JetKernelRank_finrank_quot_add
import Theorems.hex_09.hex_92.Thm_PositivityTheory_Xgn_JetKernelRank_exists_quot
import Theorems.hex_04.hex_d3.Thm_PositivityTheory_Xgn_JetKernelRank_loc
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
open Module
variable {k C : Type} [Field k] [CommRing C] [Algebra k C]
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution [IsAlgClosed k] [Module.Finite k C] (p : ℕ) [Fact p.Prime] [CharP k p] {s : ℕ} (δ : Fin s → C → C)
    (hx : ∀ χ : C →ₐ[k] k, ∃ x : Fin s → C, (∀ i, χ (x i) = 0) ∧ ∀ i j, χ (δ i (x j)) = if i = j then 1 else 0)
    (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module k V] [Module C V]
    [IsScalarTower k C V] [FiniteDimensional k V], finrank k V = n →
    ∀ (T : Fin s → V →ₗ[k] V), (∀ i c v, T i (c • v) = c • T i v + δ i c • v) → p ^ s ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ _ _ hn T hT
  rcases subsingleton_or_nontrivial V with h0 | h0
  · rw [← hn, finrank_zero_of_subsingleton]; exact dvd_zero _
  have : Module.Finite C V := Module.Finite.of_restrictScalars_finite k C V
  have hA : Module.annihilator C V ≠ ⊤ := fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv ((one_smul C v).symm.trans (Module.mem_annihilator.1 (h ▸ Submodule.mem_top) v))
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hA
  letI := Ideal.Quotient.field m
  let e : k ≃ₐ[k] C ⧸ m :=
    .ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ : C →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  have hχ : ∀ c, χ c = 0 → c ∈ m := fun c hc =>
    Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _ e.symm.injective).1 hc)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let J : Ideal C := Ideal.span {a | ∃ c, χ c = 0 ∧ a = c ^ p}
  have hJ : J ≤ m := Ideal.span_le.2 (by rintro _ ⟨c, hc, rfl⟩; exact Ideal.pow_mem_of_mem m (hχ c hc) _ (by omega))
  let N : Submodule C V := J • ⊤
  have hN : N ≠ ⊤ := fun h => by
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J ⊤
      (Module.Finite.fg_top (R := C) (M := V)) h.ge
    have : r ∈ m := hle (Module.mem_annihilator.2 fun v => hr v trivial)
    exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using m.sub_mem this (hJ hr1)))
  have hpow : ∀ i c (n : ℕ) v, T i (c ^ (n + 1) • v) = c ^ (n + 1) • T i v + ((n + 1 : ℕ) : k) • (c ^ n * δ i c) • v := by
    intro i c n
    induction n with
    | zero => intro v; simp [hT]
    | succ n ih =>
      intro v
      rw [pow_succ' c (n + 1), mul_smul, hT, ih, smul_add, smul_comm c ((n + 1 : ℕ) : k), Nat.cast_succ (n + 1),
        add_smul ((n + 1 : ℕ) : k), one_smul, ← mul_smul c (c ^ n * _), ← mul_smul (δ i c), ← mul_assoc, ← pow_succ',
        mul_comm (δ i c), add_assoc, mul_smul c]
  have hTN : ∀ i, ∀ v ∈ N, T i v ∈ N := fun i v hv => by
    refine Submodule.smul_induction_on hv (fun a ha v _ => ?_) (fun a b ha hb => by rw [map_add]; exact N.add_mem ha hb)
    induction ha using Submodule.span_induction generalizing v with
    | mem a ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have := hpow i c (p - 1) v
      rw [Nat.sub_add_cancel (by omega), CharP.cast_eq_zero, zero_smul, add_zero] at this
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨c, hc, rfl⟩) trivial
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul, map_add]; exact N.add_mem (ha v trivial) (hb v trivial)
    | smul a b _ hb => rw [smul_eq_mul, mul_comm, mul_smul]; exact hb _ trivial
  have : FiniteDimensional k (V ⧸ N) := Module.Finite.of_surjective (N.mkQ.restrictScalars k) N.mkQ_surjective
  have : FiniteDimensional k N := Module.Finite.of_injective (N.subtype.restrictScalars k) Subtype.val_injective
  have a3 := finrank_quot_add (k := k) N
  have : Nontrivial (V ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
  have a4 : 0 < finrank k (V ⧸ N) := finrank_pos
  choose T' hT' using fun i => exists_quot N (T i) (hTN i)
  obtain ⟨x, x1, x2⟩ := hx χ
  have b1 := loc p χ s (V ⧸ N) (fun c hc v => by
      obtain ⟨v, rfl⟩ := N.mkQ_surjective v
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul (Ideal.subset_span ⟨c, hc, rfl⟩) trivial))
    T' δ (fun j c v => by
      obtain ⟨v, rfl⟩ := N.mkQ_surjective v
      rw [← map_smul N.mkQ, hT', hT', ← map_smul N.mkQ, ← map_smul N.mkQ, ← map_add, hT]) x x1 x2
  have b2 := ih (finrank k N) (by omega) N rfl
    (fun i => ⟨⟨fun v => ⟨T i v, hTN i v v.2⟩, fun a b => Subtype.ext (map_add _ _ _)⟩,
      fun a b => Subtype.ext (map_smul (T i) a b.1)⟩) (fun i c v => Subtype.ext (hT i c v.1))
  rw [← hn, ← a3]
  exact dvd_add b1 b2
end PositivityTheory.Xgn.JetKernelRank
