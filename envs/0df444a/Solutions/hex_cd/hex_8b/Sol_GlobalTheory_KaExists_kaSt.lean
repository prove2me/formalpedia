-- Prove2me | solution 1 for GlobalTheory.KaExists.kaSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:11:39.835135+00:00
-- url     : https://prove2.me/submissions/84052853-bc85-45f4-96c6-4c90ad0abf20

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_91.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsAdmissibleKeyNumericalDataPrimeTo
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_95.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCompleteDiscreteValuationRingWithResidues
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantIndependentOfSectionsStatement
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_7d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversalStatement
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversallyStatement
import Definitions.hex_8c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrixStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_a7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsSquareDetComparisonScaleSec
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ab.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtIffWit
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_3d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIntegralKeyInvariantRuleCharZero
import Theorems.hex_8a.hex_18.Thm_GlobalTheory_KaExists_exists_kaVal_of_keyPB
import Theorems.hex_e0.hex_25.Thm_GlobalTheory_KaExists_exists_kaVal_complex
import Theorems.hex_92.hex_07.Thm_GlobalTheory_KaExists_exists_kaVal_dvr
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_DiscrJacobian_der_tmul
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_DiscrJacobian_mu_tmul
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_DiscrJacobian_pairing_tmul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4e.hex_62.Thm_GlobalTheory_KaIndep_Framed_g_eq
import Theorems.hex_f9.hex_b7.Thm_GlobalTheory_KaScale_kaVal_scale
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_68.hex_65.Thm_GlobalTheory_KeyGalDesc_exists_keyPB_pair
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_KeyGalDesc_g_eq
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_fd.hex_f5.Thm_GlobalTheory_KeyKa_exists_admissibleKeyNumericalData_prime_to
import Theorems.hex_77.hex_0d.Thm_GlobalTheory_KeyKa_normalAt_iff_wit
import Theorems.hex_12.hex_65.Thm_GlobalTheory_KeyLine_IsLinePt_g_eq
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_64.hex_65.Thm_GlobalTheory_KeyOfPeriod_exists_keyIn_normalAt
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_70.hex_16.Thm_GlobalTheory_T_keyInvariant_independent_of_sections
import Theorems.hex_70.hex_3d.Thm_GlobalTheory_T_koszulInvariant_locally_holomorphic_periodMatrix
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_52.hex_70.Thm_GlobalTheory_keyPB_id
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_keyPB_trans
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
attribute [local simp] GlobalTheory.DiscrJacobian.der_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.mu_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.pairing_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KaExists
open GlobalTheory.KeyGalDesc (g_eq exists_keyPB_pair)
namespace GlobalTheory.KaExists
theorem _root_.solution : Out.Laws → ThetaUnifAV → GlobalTheory.TorusAlgebraic → KeyDesc → KaSt := by
  intro hL hU hT hD g p hg hp
  classical
  obtain ⟨n, l, l', al, hA, hpM, hM, hc⟩ := exists_admissibleKeyNumericalData_prime_to g p hg hp
  refine ⟨kaExp g n l l', degProd g n l l', hc, hM, hpM, ?_⟩
  have ex : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : KeyIn K), ∃ κ : Kˣ, x.P.g = g →
      (∀ (K' : Type) [Field K'] [IsAlgClosed K'] (f : K →+* K') (x' : KeyIn K') (s' : Fin x'.P.g → RR x' n) (κ' : K'ˣ),
        KeyPB x' x f → KaVal x' n l l' al s' κ' → (κ' : K') = f κ) ∧
      ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (f : K →+* K') (x' : KeyIn K') (s' : Fin x'.P.g → RR x' n)
        (κ' : K'ˣ), KeyPB x' x f ∧ KaVal x' n l l' al s' κ' := fun K _ _ _ x => by
    by_cases hx : x.P.g = g
    · obtain ⟨κ, h₁, K', _, _, f, x', φ, w, s', κ', h₂, h₃⟩ := GlobalTheory.T.keyInvariant_independent_of_sections hL K x n l l' al (hx ▸ hA)
      exact ⟨κ, fun _ => ⟨h₁, K', inferInstance, inferInstance, f, x', s', κ',
        (KeyVia.main _ _ x x' _).1.2 ⟨_, _, h₂⟩, h₃⟩⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose ka hka using ex
  have self : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : KeyIn K) (s : Fin x.P.g → RR x n) (κ : Kˣ),
      x.P.g = g → KaVal x n l l' al s κ → (ka K x : K) = κ := fun K _ _ _ x s κ hx h =>
    ((hka K x hx).1 K _ x s κ (keyPB_id _ x) h).symm
  refine ⟨fun K _ _ _ x => ka K x, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ P hg rig hr th hth v hv th' hth' v' hv' a Mx hP ha hMx
    obtain ⟨h₁, K', _, _, f, x', s', κ', hx', hκ'⟩ := hka K ⟨P, hg, rig, hr, th, hth, v, hv⟩ hP
    obtain ⟨Q, hg₁, rig₁, hr₁, th₁, hth₁, v₁, hv₁, th₁', hth₁', v₁', hv₁', N, p₁, p₂, ha₁, hN, hd⟩ :=
      exists_keyPB_pair f P hg rig hr th hth v hv th' hth' v' hv' a Mx ha hMx
    have hQ : Q.g = g := (g_eq p₁).trans hP
    obtain ⟨s₁, κ₁, hκ₁, -⟩ := exists_kaVal_of_keyPB hL (((g_eq hx').trans hP).symm ▸ hA)
      (KeyCancel.keyPB_cancel _ _ _ _ x' _ f (RingHom.id K') hx' p₁) hκ'
    obtain ⟨κ₂, hκ₂, e⟩ := KaScale.kaVal_scale K' Q hg₁ rig₁ hr₁ th₁ hth₁ v₁ hv₁ th₁' hth₁' v₁' hv₁' (f a) N n l l' al
      s₁ κ₁ (hQ ▸ hA) ha₁ hN hκ₁
    rw [h₁ K' f _ s₁ κ₁ p₁ hκ₁, (hka K ⟨P, hg, rig, hr, th', hth', v', hv'⟩ hP).1 K' f
      ⟨Q, hg₁, rig₁, hr₁, th₁', hth₁', v₁', hv₁'⟩ s₁ κ₂ p₂ hκ₂, hd, hQ] at e
    apply f.injective
    simpa only [map_mul, map_pow] using e
  · intro K K' _ _ _ _ _ _ f x x' hx h
    obtain ⟨h₁, K'', _, _, f', x'', s, κ, hx'', hκ⟩ := hka K' x' ((g_eq h).trans hx)
    exact f'.injective ((h₁ K'' f' x'' s κ hx'' hκ).symm.trans
      ((hka K x hx).1 K'' _ x'' s κ (keyPB_trans _ _ _ x x' x'' _ _ h hx'') hκ))
  · intro R _ _ _ _ x hx hu
    obtain ⟨R', _, _, _, j, x', s', u, hj, hloc, hx', hκ⟩ := exists_kaVal_dvr hL R x (hx ▸ hA) (hx ▸ hu)
    refine ⟨R', inferInstance, inferInstance, inferInstance, j, u, hj, hloc, fun K _ _ _ f xK h => ?_⟩
    obtain ⟨s, κ, h₁, h₂⟩ := exists_kaVal_of_keyPB hL (((g_eq hx').trans hx).symm ▸ hA)
      (KeyCancel.keyPB_cancel _ _ _ x x' xK j f hx' h) hκ
    exact (self K xK s κ ((g_eq h).trans hx) h₁).trans h₂
  · intro a b hab
    have wit : ∀ q ∈ Key.phDom g, ∃ (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g),
        Wit x h u (per q) a b := fun q hq => by
      obtain ⟨x, h, hx⟩ := KeyOfPeriod.exists_keyIn_normalAt hU hT g (per q) a b hg hq.1 hq.2 hab
      obtain ⟨u, hu⟩ := (normalAt_iff_wit g x h _ a b).1 hx
      exact ⟨x, h, u, hu⟩
    have loc : ∀ q ∈ Key.phDom g, ∃ (W : Set (Fin g → Fin g → ℂ)) (V : (Fin g → Fin g → ℂ) → ℂ), IsOpen W ∧ q ∈ W ∧
        W ⊆ Key.phDom g ∧ DifferentiableOn ℂ V W ∧ ∀ q' ∈ W, ∀ (x : KeyIn ℂ) (h : x.P.g = g)
          (u : HolUnif x.P.A x.P.L g), Wit x h u (per q') a b → (ka ℂ x : ℂ) = V q' := fun q hq => by
      obtain ⟨x₀, h₀, u₀, hw⟩ := wit q hq
      obtain ⟨s₀, κ₀, hκ₀⟩ := exists_kaVal_complex hL hD x₀ (h₀ ▸ hA) (h₀ ▸ hM)
      obtain ⟨W, V, h₁, h₂, h₃, h₄, h₅⟩ := GlobalTheory.T.koszulInvariant_locally_holomorphic_periodMatrix hL hU g n l l' al a b q x₀ h₀ u₀ s₀ κ₀ hab hA hq hw hκ₀
      refine ⟨W, V, h₁, h₂, h₃, h₄, fun q' hq' x h u hx => ?_⟩
      obtain ⟨s, κ, hκ, e⟩ := h₅ q' hq' x h u hx
      exact (self ℂ x s κ h hκ).trans e
    have sym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm → per (Matrix.of.symm τ) = τ := fun τ hτ => by
      ext i j
      have := hτ.apply i j
      simp [per, Key.phSym, this]
      ring
    have val : ∀ τ : Matrix (Fin g) (Fin g) ℂ, ∃ c : ℂ, ∀ (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g),
        Wit x h u τ a b → (ka ℂ x : ℂ) = c := fun τ => by
      by_cases hτ : τ.IsSymm ∧ (τ.map Complex.im).PosDef
      · obtain ⟨W, V, -, h₂, -, -, h₅⟩ := loc (Matrix.of.symm τ) (by
          show per (Matrix.of.symm τ) ∈ ReciprocityTheory.PTheta.SiegelH (Fin g)
          rw [sym τ hτ.1]
          exact hτ)
        exact ⟨_, fun x h u hx => h₅ _ h₂ x h u ((sym τ hτ.1).symm ▸ hx)⟩
      · exact ⟨0, fun x h u hx => absurd ⟨hx.1, hx.2.1⟩ hτ⟩
    choose U hUv using val
    refine ⟨U, fun q hq => ?_, fun x h τ hτ => ?_⟩
    · obtain ⟨W, V, h₁, h₂, h₃, h₄, h₅⟩ := loc q hq
      refine ((h₄.differentiableAt (h₁.mem_nhds h₂)).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [h₁.mem_nhds h₂] with q' hq'
      obtain ⟨x, h, u, hx⟩ := wit q' (h₃ hq')
      exact (hUv _ x h u hx).symm.trans (h₅ q' hq' x h u hx)
    · obtain ⟨u, hu⟩ := (normalAt_iff_wit g x h τ a b).1 hτ
      exact hUv _ x h u hu
end GlobalTheory.KaExists
