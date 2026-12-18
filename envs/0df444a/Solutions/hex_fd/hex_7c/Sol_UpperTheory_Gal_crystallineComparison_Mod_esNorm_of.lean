-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.Mod.esNorm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T09:32:47.283376+00:00
-- url     : https://prove2.me/submissions/b076a811-0487-4141-bfe2-479931946ded

import Definitions.hex_65.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_FrobKill
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifyingMapSymplecticLevelEquivariant
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_c3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarQuotientStatement
import Definitions.hex_ad.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelValueIndependent
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
import Definitions.hex_b9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePartialBlockMap
import Definitions.hex_a4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagBundleMetricLine
import Definitions.hex_f0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedNormalModelGenericCorrespondence
import Definitions.hex_e5.hex_14.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteFlatCoverModelIntegral
import Definitions.hex_4b.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MEsNorm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_e3.hex_91.Thm_GlobalTheory_ExtT_exists_finite_extension
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_25.hex_50.Thm_GlobalTheory_HTPull_exists_objMap_pull
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_70.hex_85.Thm_GlobalTheory_UPel_HT_ES_NormCover_exists_finite_normal_model
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_UPel_HT_ES_PIsogExt_exists_isPIsog_extend
import Theorems.hex_a1.hex_71.Thm_GlobalTheory_UPel_HT_ES_existsUnique_of_openImmersion
import Theorems.hex_ca.hex_47.Thm_GlobalTheory_UPel_HT_ES_isReduced_normalModel_of_generic
import Theorems.hex_0c.hex_01.Thm_GlobalTheory_UPel_HT_ES_isTj_of_objMap_factor
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e4.hex_d0.Thm_P2M_GlobalTheory_HTSympCover_exists_objMap_cancel___b9b0364d8d77
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.EtLev GlobalTheory.crystallineComparison UpperTheory.SubgroupJ UpperTheory.D3

private theorem eq_zero_or_of_mul_eq_zero_of_add_reg {A : Type} [CommRing A] [IsLocalRing A] [IsIntegrallyClosed A]
    {a b : A} (hab : a * b = 0) (hreg : a + b ∈ nonZeroDivisors A) : a = 0 ∨ b = 0 := by
  let F := FractionRing A
  have hinj : Function.Injective (algebraMap A F) := IsLocalization.injective F le_rfl
  let e : F := IsLocalization.mk' F a (⟨a + b, hreg⟩ : nonZeroDivisors A)
  have hu : IsUnit (algebraMap A F (a + b)) := IsLocalization.map_units F (⟨a + b, hreg⟩ : nonZeroDivisors A)
  have he : e * algebraMap A F (a + b) = algebraMap A F a := IsLocalization.mk'_spec F a ⟨a + b, hreg⟩
  have hidem : e * e = e := by
    apply hu.mul_right_cancel
    apply hu.mul_right_cancel
    have h2 : algebraMap A F a * algebraMap A F (a + b) = algebraMap A F a * algebraMap A F a := by
      rw [← map_mul, ← map_mul, mul_add, hab, add_zero]
    calc e * e * algebraMap A F (a + b) * algebraMap A F (a + b)
        = (e * algebraMap A F (a + b)) * (e * algebraMap A F (a + b)) := by ring
      _ = algebraMap A F a * algebraMap A F a := by rw [he]
      _ = algebraMap A F a * algebraMap A F (a + b) := h2.symm
      _ = e * algebraMap A F (a + b) * algebraMap A F (a + b) := by rw [he]
  have hint : IsIntegral A e := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by simp)
    · simp [Polynomial.eval₂_sub, pow_two, hidem]
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 hint
  have hcc : c * c = c := hinj (by rw [map_mul, hc, hidem])
  have hca : c * (a + b) = a := hinj (by rw [map_mul, hc, he])
  have h01 : c = 0 ∨ c = 1 := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with h | h
    · right
      exact h.mul_left_cancel (by rw [hcc, _root_.mul_one])
    · left
      have : (1 - c) * c = 0 := by rw [sub_mul, _root_.one_mul, hcc, sub_self]
      exact h.mul_right_eq_zero.1 this
  rcases h01 with rfl | rfl
  · left
    simpa using hca.symm
  · right
    simpa using hca

private theorem isDomain_of_isReduced_of_isIntegrallyClosed (A : Type) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsReduced A] [IsIntegrallyClosed A] : IsDomain A := by
  classical
  by_contra hdom
  have hbot : ¬ (⊥ : Ideal A).IsPrime := fun h => hdom (IsDomain.of_bot_isPrime A)
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hzero : ∀ x : A, (∀ Q ∈ minimalPrimes A, x ∈ Q) → x = 0 := fun x hx => by
    have : x ∈ (⊥ : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact (Submodule.mem_sInf).2 hx
    obtain ⟨n, hn⟩ := this
    exact (IsNilpotent.eq_zero ⟨n, by simpa using hn⟩)
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := IsLocalRing.maximalIdeal A) bot_le
  have hPp : P.IsPrime := Ideal.minimalPrimes_isPrime hP
  have hprime : ∀ Q ∈ minimalPrimes A, Q.IsPrime := fun Q hQ => Ideal.minimalPrimes_isPrime hQ
  have hle : ∀ Q ∈ minimalPrimes A, ∀ Q' ∈ minimalPrimes A, Q ≤ Q' → Q = Q' := fun Q hQ Q' hQ' h =>
    le_antisymm h (hQ'.2 hQ.1 h)
  let T : Finset (Ideal A) := hfin.toFinset.erase P
  have hT : ∀ Q ∈ T, Q ∈ minimalPrimes A ∧ Q ≠ P := fun Q hQ => by
    have := Finset.mem_erase.1 hQ
    exact ⟨hfin.mem_toFinset.1 this.2, this.1⟩
  have hTm : ∀ Q ∈ minimalPrimes A, Q ≠ P → Q ∈ T := fun Q hQ h =>
    Finset.mem_erase.2 ⟨h, hfin.mem_toFinset.2 hQ⟩

  obtain ⟨a, haP, ha⟩ : ∃ a ∈ P, a ∉ ⋃ i ∈ (↑(insert ⊥ T) : Set (Ideal A)), (i : Set A) := by
    by_contra hcon
    push_neg at hcon
    have hsub : (P : Set A) ⊆ ⋃ i ∈ (↑(insert ⊥ T) : Set (Ideal A)), ((id i : Ideal A) : Set A) := hcon
    obtain ⟨Q, hQ, hPQ⟩ := (Ideal.subset_union_prime (⊥ : Ideal A) (⊥ : Ideal A)
      (fun i hi h1 _ => (hT i ((Finset.mem_insert.1 hi).resolve_left h1)).1 |> hprime i)).1 hsub
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact hbot ((le_bot_iff.1 hPQ) ▸ hPp)
    · exact (hT Q hQ).2 (hle P hP Q (hT Q hQ).1 hPQ).symm
  have ha0 : a ≠ 0 := fun h => ha (by
    simp only [Set.mem_iUnion]
    exact ⟨⊥, by simp, by simp [h]⟩)
  have haT : ∀ Q ∈ T, a ∉ Q := fun Q hQ h => ha (by
    simp only [Set.mem_iUnion]
    exact ⟨Q, by simp [hQ], h⟩)

  obtain ⟨b, hbT, hbP⟩ : ∃ b ∈ T.inf id, b ∉ P := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' hPp).1 (show T.inf id ≤ P from hcon)
    exact (hT Q hQ).2 (hle Q (hT Q hQ).1 P hP hQP)
  have hbT' : ∀ Q ∈ T, b ∈ Q := fun Q hQ => by
    have := Finset.inf_le (f := id) hQ
    exact this hbT
  have hab : a * b = 0 := hzero _ fun Q hQ => by
    by_cases h : Q = P
    · exact h ▸ Ideal.mul_mem_right _ _ haP
    · exact Ideal.mul_mem_left _ _ (hbT' Q (hTm Q hQ h))
  have hreg : a + b ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    refine hzero x fun Q hQ => ?_
    have hQp := hprime Q hQ
    have hx' : x * (a + b) ∈ Q := hx ▸ Q.zero_mem
    refine (hQp.mem_or_mem hx').resolve_right fun hs => ?_
    by_cases h : Q = P
    · subst h
      exact hbP ((Q.add_mem_iff_right haP).1 hs)
    · have hm := hTm Q hQ h
      exact haT Q hm ((Q.add_mem_iff_left (hbT' Q hm)).1 hs)
  rcases eq_zero_or_of_mul_eq_zero_of_add_reg hab hreg with h | h
  · exact ha0 h
  · exact hbP (h ▸ P.zero_mem)
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace UpperTheory.Gal.crystallineComparison.Mod
theorem _root_.solution (hG : UpperTheory.Gal.crystallineComparison.Mod.EsGen) : UpperTheory.Gal.crystallineComparison.Mod.EsNorm := by
  intro p _ D R _ _ _ _ b N h3 hcop hp r w j c hw hu hj hc hm M
  obtain ⟨Y₀, s₀, t₀, gs, gt, o₀, o₀', ms₀, mt₀, ψ₀, hst₀, hgs, hgt, hfgs, hegs, hfgt, hegt, hiso₀, htj₀, huniv₀⟩ :=
    hG p D R b N h3 hcop hp r w j c hw hu hj hc hm M
  obtain ⟨Y, s, i, hio, hid, hi, hfs, hnorm, hflat, hnoeth, hext⟩ :=
    NormCover.exists_finite_normal_model p D R b N hp M Y₀ s₀ gs hfgs hegs hgs
  obtain ⟨t, hit, ht, hft⟩ := GlobalTheory.ExtT.exists_finite_extension p D R b N h3 hcop hp r w j c hw hu hj hc hm M
    Y₀ s₀ t₀ gs gt o₀ o₀' ms₀ mt₀ ψ₀ hst₀ hgs hgt hfgs hegs hfgt hegt hiso₀ htj₀ Y s i hio hid hi hfs hnorm hflat
    hnoeth hext
  have hred : AlgebraicGeometry.IsReduced Y :=
    isReduced_normalModel_of_generic p D R b N hp M Y₀ s₀ gs hgs hegs Y s i hio hi hflat hext
  have hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y) := fun y => by
    haveI := hnorm y
    exact isDomain_of_isReduced_of_isIntegrallyClosed _
  obtain ⟨o, ⟨ms⟩⟩ := GlobalTheory.HTPull.exists_objMap_pull p D R b N M.X Y M.s s M.univ
  have hpt := GlobalTheory.HTPull.exists_objMap_pull p D R b N M.X Y M.s t M.univ
  rw [ht] at hpt
  obtain ⟨o', ⟨mt⟩⟩ := hpt
  subst hi
  subst hit
  obtain ⟨m, -⟩ := GlobalTheory.HTSympCover.exists_objMap_cancel_φ ms₀ ms
  obtain ⟨m', -⟩ := GlobalTheory.HTSympCover.exists_objMap_cancel_φ mt₀ mt
  obtain ⟨ψ, hiso, hcomm⟩ := PIsogExt.exists_isPIsog_extend p D R b N h3 hcop j c hc Y₀ Y i _ _ hio hid hnoeth
    hnorm hdom o o' o₀ o₀' m m' ψ₀ hiso₀
  refine ⟨Y, s, t, o, o', ms, mt, ψ, ht.symm, hfs, hft, hnorm, hflat, hiso, ?_, ?_⟩
  · exact isTj_of_objMap_factor p D R b N r w j Y₀ Y i _ _ o o' o₀ o₀' m m' ψ₀ ψ hcomm hext htj₀
  · exact existsUnique_of_openImmersion p D R b N h3 hcop r w j c M Y₀ Y i (i ≫ s) s _ _ o o' o₀ o₀' m m'
      ψ₀ ψ hio rfl hcomm hext huniv₀
end UpperTheory.Gal.crystallineComparison.Mod
