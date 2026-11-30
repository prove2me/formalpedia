-- Prove2me | solution 1 for GlobalTheory.Shares.shareRhoR_of_anFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:46:15.963513+00:00
-- url     : https://prove2.me/submissions/7d94cdaa-8dca-4ce9-a7eb-aa0dd8fd45e5

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardExponentsAndChooseRatioBoundsPairStatement
import Definitions.hex_3a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsValueBasisInSpanningFormsStatement
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShareRhoROfAnFacts
import Theorems.hex_1e.hex_ab.Thm_GlobalTheory_Shares_finite_sum_le
import Theorems.hex_07.hex_53.Thm_GlobalTheory_Shares_graded_prod_pow_mul
import Theorems.hex_1b.hex_45.Thm_P2M_GlobalTheory_Shares_addL_zero__d4927c62b97f
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_a2.Thm_GlobalTheory_T_card_exponents_and_choose_ratio_bounds_pair
import Theorems.hex_35.hex_90.Thm_GlobalTheory_T_exists_valueBasis_in_spanning_forms
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_T_genericSections_polynomial_dictionary
import Theorems.hex_fe.hex_00.Thm_GlobalTheory_T_indep_span_rank_transfer_largeField_complex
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
attribute [local simp] Formalism.H.dualEquiv_apply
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



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares
namespace GlobalTheory.Shares
theorem _root_.solution : ∀ (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (j : ℕ) (X : PJ D B P j) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData X ka wL wF) (R : Rdg X) (t : Idx D j G.N → ℂ) (T : ℕ) (Mg : Submodule B.KO (B.Cusp j ka)) (δ : ℕ) (xs : Fin δ → R.Y), R.Generic t → AnFacts R G.w t ka wF T Mg xs → addL wF wL T = ka → 2 ≤ WeightFamilies.dimY D j → 11 * WeightFamilies.dimY D j ^ 2 ≤ T → LatAt B j ka → ∀ S : Scal B, ShareRhoR G S T (X.rk ka (B.Mlat j ka)) := by
  intro D B P j X ka wL wF G R t T Mg δ xs hgen hA hka hD hT hLat S la
  classical
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := GlobalTheory.T.genericSections_polynomial_dictionary D B P j X R la G.N wL G.w t
  have hDT : WeightFamilies.dimY D j < T := by nlinarith
  obtain ⟨b1, b2⟩ := GlobalTheory.T.card_exponents_and_choose_ratio_bounds_pair (WeightFamilies.dimY D j) T
  obtain ⟨θ, -, hθ⟩ := GlobalTheory.T.exists_valueBasis_in_spanning_forms D B P j X ka wL wF G.N G.w R t T Mg δ xs hA Set.univ Submodule.span_univ

  have hd : X.rk ka (B.Mlat j ka) = Module.finrank ℂ (R.sp ka Set.univ) := by
    have h1 := (d8 ka ⊤).2
    rw [Submodule.top_coe] at h1
    rw [h1]
    unfold PJ.rk
    have : Submodule.span B.KO (B.Mlat j ka : Set (B.Cusp j ka)) = ⊤ := Submodule.IsLattice.span_eq_top (self := hLat)
    rw [this]
  haveI hfin : FiniteDimensional ℂ (R.sp ka Set.univ) := by
    have h1 := (d8 ka ⊤).1
    rwa [Submodule.top_coe] at h1

  set a := a0 D j T with ha
  have haD : WeightFamilies.dimY D j + a = T := by rw [ha]; unfold a0; omega
  let p1 : Fin (WeightFamilies.dimY D j + 1) → MvPolynomial (Idx D j G.N) X.Forms := fun i =>
    ∑ k, MvPolynomial.X (i, k) * MvPolynomial.C (X.inc wL (G.w k))
  let pm : (Fin (WeightFamilies.dimY D j) → ℕ) → MvPolynomial (Idx D j G.N) X.Forms := fun α => ∏ i, p1 i.succ ^ α i
  have pmK : ∀ α, toRp X la G.N (pm α) = secPow X la G.w α := by
    intro α
    simp only [pm, map_prod, map_pow, secPow]
    exact Finset.prod_congr rfl fun i _ => by rw [(d1 i.succ).1]
  have pmC : ∀ α, R.toFn t (pm α) = R.mon G.w t α := by
    intro α
    simp only [pm, map_prod, map_pow, Rdg.mon]
    exact Finset.prod_congr rfl fun i _ => by rw [(d1 i.succ).2.1]
  have hstep : ∀ n i x, OfWt X (addL wF wL n) x → OfWt X (addL wF wL (n + 1)) (p1 i * x) := by
    intro n i x hx
    rw [← wadd_addL]
    exact d4 _ _ _ _ (d1 i).2.2 hx
  have hpm : ∀ α n x, OfWt X (addL wF wL n) x → OfWt X (addL wF wL (n + ∑ i, α i)) (pm α * x) := fun α n x hx =>
    graded_prod_pow_mul (fun n x => OfWt X (addL wF wL n) x) (fun i : Fin (WeightFamilies.dimY D j) => p1 i.succ)
      (fun n i x hx => hstep n i.succ x hx) α Finset.univ n x hx
  have hp0 : ∀ m n x, OfWt X (addL wF wL n) x → OfWt X (addL wF wL (n + m)) (p1 0 ^ m * x) := fun m n x hx => by
    simpa using graded_prod_pow_mul (fun n x => OfWt X (addL wF wL n) x) (fun _ : Unit => p1 0)
      (fun n _ x hx => hstep n 0 x hx) (fun _ => m) Finset.univ n x hx
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := B.KO) (M := B.Cusp j (X.wF0 wL wF))
  haveI : Finite {α : Fin (WeightFamilies.dimY D j) → ℕ // ∑ i, α i = a} :=
    ((finite_sum_le (WeightFamilies.dimY D j) a).subset (t := {α | ∑ i, α i = a}) fun α (h : ∑ i, α i = a) => h.le).to_subtype
  haveI : Finite {α : Fin (WeightFamilies.dimY D j) → ℕ // ∑ i, α i < a} :=
    ((finite_sum_le (WeightFamilies.dimY D j) a).subset (t := {α | ∑ i, α i < a}) fun α (h : ∑ i, α i < a) => h.le).to_subtype
  letI := Fintype.ofFinite {α : Fin (WeightFamilies.dimY D j) → ℕ // ∑ i, α i = a}
  letI := Fintype.ofFinite {α : Fin (WeightFamilies.dimY D j) → ℕ // ∑ i, α i < a}
  let q : {α : Fin (WeightFamilies.dimY D j) → ℕ // ∑ i, α i = a} × Fin n → MvPolynomial (Idx D j G.N) X.Forms := fun p =>
    pm p.1.1 * MvPolynomial.C (X.inc (X.wF0 wL wF) (b p.2))
  have hq : ∀ p, OfWt X ka (q p) := by
    intro p
    have := hpm p.1.1 (WeightFamilies.dimY D j) _ (d3 (X.wF0 wL wF) (b p.2))
    rwa [p.1.2, haD, hka] at this
  have htr := (GlobalTheory.T.indep_span_rank_transfer_largeField_complex D B P j X R la G.N t hgen ka _ q hq).2.2

  have hK : Submodule.span (Kp X la G.N) (zAll G la S T) ≤
      Submodule.span (Kp X la G.N) (Set.range fun p => toRp X la G.N (q p)) := by
    rw [Submodule.span_le]
    rintro _ ⟨α, F, hα, -, rfl⟩
    have hF := emb_mem_Vw X la G.N _ F
    rw [Vw_eq_span_image X la G.N _ hb] at hF
    have := Submodule.mem_map_of_mem (f := LinearMap.mulLeft (Kp X la G.N) (secPow X la G.w α)) hF
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(⟨α, hα⟩, k), ?_⟩
    simp only [q, map_mul, pmK, (d2 _).1, LinearMap.mulLeft_apply]

  have hC : Submodule.span ℂ (Set.range fun p => R.toFn t (q p)) ≤ R.deep G.w t (X.wF0 wL wF) a := by
    refine Submodule.span_mono ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨p.1.1, R.ev (X.inc _ (b p.2)), p.1.2, Submodule.subset_span ⟨b p.2, trivial, rfl⟩, ?_⟩
    simp only [q, map_mul, pmC, (d2 _).2]
  have hCk : Submodule.span ℂ (Set.range fun p => R.toFn t (q p)) ≤ R.sp ka Set.univ := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact (d5 ka _ (hq p)).2
  obtain ⟨hli, hdis⟩ := hA.indep δ (fun i => R.ev (X.inc wF (θ i)))
    (fun i => Submodule.subset_span ⟨θ i, trivial, rfl⟩) hθ
  rw [← ha] at hli hdis
  have hLk : Submodule.span ℂ (Set.range (R.lead G.w t T a fun i => R.ev (X.inc wF (θ i)))) ≤ R.sp ka Set.univ := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have h0 : OfWt X (addL wF wL 0) (MvPolynomial.C (X.inc wF (θ p.2)) : MvPolynomial (Idx D j G.N) X.Forms) := by
      rw [addL_zero']; exact d3 _ _
    have h1 := hpm p.1.1 _ _ (hp0 (T - ∑ i, p.1.1 i) _ _ h0)
    have h2 := p.1.2
    rw [show 0 + (T - ∑ i, p.1.1 i) + ∑ i, p.1.1 i = T by omega, hka] at h1
    have h3 := (d5 ka _ h1).2
    rw [map_mul, map_mul, map_pow, pmC, (d1 0).2.1, (d2 _).2, ← mul_assoc] at h3
    exact h3
  have hrk := finrank_span_eq_card hli
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hrk
  have hcard : Nat.card {α : Fin (WeightFamilies.dimY D j) → ℕ // ∑ i, α i < a} = (T - 1).choose (WeightFamilies.dimY D j) :=
    b1 (by omega) hDT
  rw [hcard] at hrk
  haveI := Submodule.finiteDimensional_of_le hLk
  haveI := Submodule.finiteDimensional_of_le hCk
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℂ (Set.range (R.lead G.w t T a fun i => R.ev (X.inc wF (θ i)))))
    (Submodule.span ℂ (Set.range fun p => R.toFn t (q p)))
  rw [(hdis.mono_right hC).eq_bot, finrank_bot, add_zero, hrk] at hsum
  have hle := Submodule.finrank_mono (sup_le hLk hCk)
  haveI : FiniteDimensional (Kp X la G.N)
      (Submodule.span (Kp X la G.N) (Set.range fun p => toRp X la G.N (q p))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hKle := Submodule.finrank_mono hK
  rw [hd]
  refine (b2 δ _ _ hD hT hA.upper).1 ?_
  rw [mul_comm δ]
  omega
end GlobalTheory.Shares
