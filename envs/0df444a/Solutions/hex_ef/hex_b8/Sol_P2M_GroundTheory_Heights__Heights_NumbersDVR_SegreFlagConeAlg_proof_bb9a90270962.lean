-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagConeAlg_proof_bb9a90270962
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:23.85197+00:00
-- url     : https://prove2.me/submissions/c64c8324-5f92-4f57-b423-5224468fd9a8

import Mathlib
import Definitions.hex_5d.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagConeAlg
import Definitions.hex_40.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairConeAlg
import Definitions.hex_04.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureModel
import Definitions.hex_8e.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagConeAlg
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagConeAlg_apply_castLE_b8045d7b44e9
import Theorems.hex_a3.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagConeAlg_exists_coords_ec5c050ef0b1
import Theorems.hex_b4.hex_06.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagConeAlg_expand_coords_9a11dc23b2ee
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_9c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_proof_387d54420c16
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_51.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByEffectiveDivisor_proof_d4a5ba733edb
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_1a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_proof_010201f3d63e
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898
import Theorems.hex_7e.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DvrConeDimTrdeg_proof_ce0aad506dca
import Theorems.hex_cb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveCase_proof_2840aa95fc22
import Theorems.hex_53.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_proof_646ba4495f03
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_88.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_proof_721ec022f47c
import Theorems.hex_5e.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_proof_f8c74c67c7b2
import Theorems.hex_da.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimGe_proof_0b250c56ce6b
import Theorems.hex_1e.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_proof_2daf7a7447fa
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_75.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDim_proof_b3053cf7626b
import Theorems.hex_4e.hex_01.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_proof_18c0626f7a7a
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_df.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_proof_325536bdb97b
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_0d.hex_68.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_proof_60a444887d99
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_f0.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairConeAlg_isAlgebraic_of_mulVec_25b1546582a0
import Theorems.hex_18.hex_51.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairConeAlg_proof_3eeff9d46f10
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_31.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_proof_61b56da860aa
import Theorems.hex_e9.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagClosureModel_exists_flag_ne_zero_7e490c4f9b6d
import Theorems.hex_6b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagClosureModel_proof_518eb459a482
import Theorems.hex_b4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_proof_6c6707f798bb
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_1c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_proof_5536281ab8d6
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_20.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TwistedDualGensExpress_proof_3bf0a19a84b7
import Theorems.hex_ea.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TwistedDualGensSpan_proof_984f8b2ec229
import Theorems.hex_fc.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_proof_3d83087b97ab
import Theorems.hex_4c.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorsCommute_proof_79421367f623
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open PairConeAlg SegreFlagConeAlg SegreFlagClosureModel GenericProjClosureDim
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace SegreFlagConeAlg
theorem _root_.solution : SegreFlagConeAlg.Statement := by
  intro O _ _ _ ϖ hϖ Ω _ _ K _ _ ι _ y d hV N E _ _ B B' hB w w' x x' f g hfl M M' a₀ a₀' φ φ' hφ hφ'
    Φ _ _ _ _ e t ht k hk hkN
  classical

  have hne : ∀ k, ∃ j, y ⟨k, j⟩ ≠ 0 := fun k => by
    obtain ⟨j, hj⟩ := hV.multiProj.relevant k
    refine ⟨j, fun h0 => hj ?_⟩
    rw [pointIdeal, RingHom.mem_ker]
    simp [pointConeMap, h0]
  choose c hc using hne
  have hyc : segreVec y c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc k
  have hli := ht.linearIndependent
  have hspan := TwistedDualGensSpan.proof O Ω K ι y N E B a₀ M φ hφ c hyc
  have hspan' := TwistedDualGensSpan.proof O Ω K ι y N E B' a₀' M' φ' hφ' c hyc

  let R : Module.Dual Ω E →ₗ[Ω] (Fin k → Ω) :=
    LinearMap.pi fun j => Module.Dual.eval Ω E (w (Fin.castLE hkN j))
  have hR : ∀ ψ j, R ψ j = ψ (w (Fin.castLE hkN j)) := fun _ _ => rfl
  have hRsurj : Function.Surjective R := by
    intro a
    refine ⟨∑ j, a j • w.coord (Fin.castLE hkN j), funext fun j' => ?_⟩
    rw [hR, LinearMap.sum_apply, Finset.sum_eq_single j']
    · simp
    · intro j _ hj
      simp [(Fin.castLE_injective hkN).ne hj]
    · simp

  obtain ⟨l, hl⟩ : ∃ l : Fin k → Fin M,
      LinearIndependent Ω (fun i : Fin k => fun j : Fin k => φ (l i) (w (Fin.castLE hkN j))) := by
    obtain ⟨κ, a, ha, hsp, hind⟩ := exists_linearIndependent' Ω (R ∘ φ)
    have : Finite κ := Finite.of_injective a ha
    have := Fintype.ofFinite κ
    have hcard : Fintype.card κ = k := by
      rw [← finrank_span_eq_card hind, hsp, Set.range_comp, Submodule.span_image, hspan, Submodule.map_top,
        LinearMap.range_eq_top.2 hRsurj, finrank_top, Module.finrank_fin_fun]
    let σ := Fintype.equivFinOfCardEq hcard
    exact ⟨a ∘ σ.symm, hind.comp σ.symm σ.symm.injective⟩
  obtain ⟨m', hm'⟩ := exists_flag_ne_zero w e hli φ' hspan' hk hkN

  have hϖ0 : algebraMap O Ω ϖ ≠ 0 := by
    intro h0
    have hmem : ϖ ∈ (pointIdeal O y).comap (C : O →+* MRing ι O) := by
      rw [Ideal.mem_comap, pointIdeal, RingHom.mem_ker, pointConeMap, aeval_C, MvPolynomial.algebraMap_apply, h0,
        map_zero]
    rw [hV.noTorsion] at hmem
    exact hϖ.ne_zero (Ideal.mem_bot.1 hmem)

  have hsec : ∀ q : Fin k, ∃ v ∈ B.lat c, (∀ j, Fin.castLE hkN q < j → w.repr v j = 0) ∧
      w.repr v (Fin.castLE hkN q) = 1 * ∏ k', y ⟨k', c k'⟩ ^ x (Fin.castLE hkN q) k' := by
    intro q
    have hmem : (1 * ∏ k', y ⟨k', c k'⟩ ^ x (Fin.castLE hkN q) k' : Ω) ∈
        degLat O y (x (Fin.castLE hkN q)) c := ⟨1, Subalgebra.one_mem _, rfl⟩
    rw [← hfl.flag.graded c hyc (Fin.castLE hkN q)] at hmem
    exact hmem
  choose u hu hup hud using hsec
  have hlt : ∀ (q : Fin k) (j : Fin N), (q : ℕ) < (j : ℕ) → w.repr (u q) j = 0 := fun q j h =>
    hup q j (by rw [Fin.lt_def, Fin.val_castLE]; exact h)
  have hhi : ∀ (q : Fin k) (j : Fin N), k ≤ (j : ℕ) → w.repr (u q) j = 0 := fun q j h => hlt q j (by omega)

  set T : Matrix (Fin k) (Fin k) Ω := Matrix.of fun q j : Fin k => w.repr (u q) (Fin.castLE hkN j) with hT
  have hTdet : T.det ≠ 0 := by
    have hlow : T.IsLowerTriangular := by
      intro i j hij
      exact hlt i _ (by rw [Fin.val_castLE]; exact Fin.lt_def.1 (show i < j from hij))
    rw [Matrix.det_of_isLowerTriangular T hlow]
    refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
    rw [hT, Matrix.of_apply, hud q, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun k' _ => zpow_ne_zero _ (hc k')
  obtain ⟨s', hs'⟩ := exists_coords hkN w u hhi hTdet (flagCoord w e t k) (fun j hj => by
    simp only [flagCoord]
    rw [if_neg (not_lt.2 hj)])
  set Y : Ω := ∏ k, y ⟨k, c k⟩ ^ a₀ k with hYdef
  set Y' : Ω := ∏ k, y ⟨k, c k⟩ ^ a₀' k with hY'def
  have hY : Y ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k)
  have hY' : Y' ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k)

  let Rows : Matrix (Fin k) (Fin k) Ω := Matrix.of fun i j : Fin k => φ (l i) (w (Fin.castLE hkN j))
  have hRows : Rows.det ≠ 0 := by
    have hu : IsUnit Rows := Matrix.linearIndependent_rows_iff_isUnit.1 hl
    exact ((Matrix.isUnit_iff_isUnit_det Rows).1 hu).ne_zero
  let Gm : Matrix (Fin k) (Fin k) Ω := fun i q => φ (l i) (u q) / Y
  have hGm : Gm = Y⁻¹ • (Rows * T.transpose) := by
    ext i q
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    show φ (l i) (u q) / Y = _
    rw [apply_castLE hkN w (u q) (hhi q) (φ (l i)), div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Rows, hT, Matrix.of_apply, Matrix.transpose_apply]
    ring
  have hdet : Gm.det ≠ 0 := by
    rw [hGm, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hY)) (mul_ne_zero hRows hTdet)

  have key : ∀ A1 : Subalgebra O (MvPolynomial (Option (Option K)) Φ),
      (∀ q : Σ k, ι k, C (algebraMap Ω Φ (y q)) * X (some (some q.1)) ∈ A1) →
      (∀ i, C (flagClosurePt y w e φ φ' t k ⟨some none, l i⟩) * X (some none) ∈ A1) →
      C (flagClosurePt y w e φ φ' t k ⟨none, m'⟩) * X none ∈ A1 →
      ∀ p : Σ o, bundleIdx (bundleIdx ι M) M' o,
        IsAlgebraic A1 (C (flagClosurePt y w e φ φ' t k p) * X p.1) := by
    intro A1 h1 h2 h3
    let AC := Subalgebra.algebraicClosure A1 (MvPolynomial (Option (Option K)) Φ)
    have hA : ∀ x ∈ A1, x ∈ AC := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : A1)
    let ψ : Ω →+* MvPolynomial (Option (Option K)) Φ := (C : Φ →+* _).comp (algebraMap Ω Φ)
    have hψ : ∀ a, ψ a = C (algebraMap Ω Φ a) := fun _ => rfl

    let G : Subalgebra O Ω :=
      { carrier := {a | ψ a ∈ AC}
        mul_mem' := fun {a b} ha hb => by
          show ψ (a * b) ∈ AC
          rw [map_mul]
          exact AC.mul_mem ha hb
        add_mem' := fun {a b} ha hb => by
          show ψ (a + b) ∈ AC
          rw [map_add]
          exact AC.add_mem ha hb
        algebraMap_mem' := fun r => by
          show ψ (algebraMap O Ω r) ∈ AC
          have : ψ (algebraMap O Ω r) = algebraMap O (MvPolynomial (Option (Option K)) Φ) r := by
            rw [hψ, ← IsScalarTower.algebraMap_apply, MvPolynomial.algebraMap_apply]
          rw [this]
          exact hA _ (A1.algebraMap_mem r) }
    have hratio : ∀ k j, ψ (y ⟨k, j⟩ / y ⟨k, c k⟩) ∈ AC := by
      intro k j
      have h0 : C (algebraMap Ω Φ (y ⟨k, c k⟩)) * X (some (some k)) ∈
          nonZeroDivisors (MvPolynomial (Option (Option K)) Φ) :=
        mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by rw [← hψ]; exact (map_ne_zero ψ).2 (hc k)) (X_ne_zero _))
      refine IsAlgebraic.of_mul h0 (hA _ (h1 ⟨k, c k⟩)) ?_
      have : C (algebraMap Ω Φ (y ⟨k, c k⟩)) * X (some (some k)) * ψ (y ⟨k, j⟩ / y ⟨k, c k⟩) =
          C (algebraMap Ω Φ (y ⟨k, j⟩)) * X (some (some k)) := by
        rw [hψ, mul_right_comm, ← map_mul, ← map_mul, mul_div_cancel₀ _ (hc k)]
      rw [this]
      exact hA _ (h1 ⟨k, j⟩)
    have hchart : chartRing O (segreVec y) c ≤ G := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      show ψ (segreVec y j / segreVec y c) ∈ AC
      rw [segreVec, segreVec, ← Finset.prod_div_distrib, map_prod]
      exact Subalgebra.prod_mem AC fun k _ => hratio k (j k)
    have hϖG : ψ (algebraMap O Ω ϖ) ∈ AC := G.algebraMap_mem ϖ

    have hg : ∀ l q, ψ (φ l (u q) / Y) ∈ AC := by
      intro l q
      obtain ⟨a, ha, hrep⟩ := hφ.sections c hyc l (u q) (hu q)
      have : φ l (u q) / Y = a := by rw [hrep, mul_div_cancel_right₀ _ hY]
      rw [this]
      exact hchart ha
    have hg' : ∀ l q, ψ (φ' l (u q) / Y') ∈ AC := by
      intro l q
      obtain ⟨m, hm⟩ := (hB c hyc).1 (u q) (hu q)
      obtain ⟨a, ha, hrep⟩ := hφ'.sections c hyc l _ hm
      rw [map_smul, smul_eq_mul] at hrep
      have h0 : ψ (algebraMap O Ω ϖ ^ m) ∈ nonZeroDivisors (MvPolynomial (Option (Option K)) Φ) :=
        mem_nonZeroDivisors_of_ne_zero ((map_ne_zero ψ).2 (pow_ne_zero _ hϖ0))
      have hpow : ψ (algebraMap O Ω ϖ ^ m) ∈ AC := by
        rw [map_pow]
        exact AC.pow_mem hϖG m
      refine IsAlgebraic.of_mul h0 hpow ?_
      rw [← map_mul, mul_div_assoc', hrep, mul_div_cancel_right₀ _ hY']
      exact hchart ha

    let W : Fin k → MvPolynomial (Option (Option K)) Φ := fun q =>
      C (algebraMap Ω Φ Y * s' q) * X (some none)
    have hx : ∀ lφ, C (flagClosurePt y w e φ φ' t k ⟨some none, lφ⟩) * X (some none) =
        ∑ q, ψ (φ lφ (u q) / Y) * W q := by
      intro lφ
      have := expand_coords u s' (φ lφ) _ (hs' (φ lφ)) Y Y (some none : Option (Option K))
      rw [div_self hY, map_one, one_mul] at this
      exact this.symm
    have hW : ∀ q, W q ∈ AC := by
      intro q
      refine isAlgebraic_of_mulVec (Gm.map ψ) W (fun i j => hg _ _) (fun i => ?_) ?_ q
      · have : ((Gm.map ψ).mulVec W) i = ∑ q, ψ (φ (l i) (u q) / Y) * W q := rfl
        rw [this, ← hx (l i)]
        exact hA _ (h2 i)
      · show (ψ.mapMatrix Gm).det ≠ 0
        rw [← RingHom.map_det]
        exact (map_ne_zero ψ).2 hdet
    rintro ⟨(_ | _ | k'), j⟩
    ·
      let P : Fin M' → MvPolynomial (Option (Option K)) Φ := fun l' => ∑ q, ψ (φ' l' (u q) / Y') * W q
      have hP : ∀ l', P l' =
          C (algebraMap Ω Φ (Y / Y') * flagClosurePt y w e φ φ' t k ⟨none, l'⟩) * X (some none) :=
        fun l' => expand_coords u s' (φ' l') _ (hs' (φ' l')) Y Y' (some none : Option (Option K))
      have hPA : ∀ l', P l' ∈ AC := fun l' => Subalgebra.sum_mem AC fun q _ => AC.mul_mem (hg' l' q) (hW q)
      have hP0 : P m' ∈ nonZeroDivisors (MvPolynomial (Option (Option K)) Φ) := by
        rw [hP]
        refine mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ?_ (X_ne_zero _))
        rw [Ne, C_eq_zero]
        exact mul_ne_zero ((map_ne_zero _).2 (div_ne_zero hY hY')) hm'
      refine IsAlgebraic.of_mul hP0 (hPA m') ?_
      have : P m' * (C (flagClosurePt y w e φ φ' t k ⟨none, j⟩) * X none) =
          P j * (C (flagClosurePt y w e φ φ' t k ⟨none, m'⟩) * X none) := by
        rw [hP m', hP j]
        simp only [map_mul]
        ring
      rw [this]
      exact AC.mul_mem (hPA j) (hA _ h3)
    ·
      show C (flagClosurePt y w e φ φ' t k ⟨some none, j⟩) * X (some none) ∈ AC
      rw [hx]
      exact Subalgebra.sum_mem AC fun q _ => AC.mul_mem (hg j q) (hW q)
    ·
      exact hA _ (h1 ⟨k', j⟩)
  exact ⟨l, m', hl, hm', key _ (fun q => Algebra.subset_adjoin (Or.inl ⟨q, rfl⟩))
    (fun i => Algebra.subset_adjoin (Or.inr ⟨Sum.inl i, rfl⟩))
    (Algebra.subset_adjoin (Or.inr ⟨Sum.inr (), rfl⟩))⟩
end SegreFlagConeAlg
end GroundTheory.Heights₂.Heights.NumbersDVR
