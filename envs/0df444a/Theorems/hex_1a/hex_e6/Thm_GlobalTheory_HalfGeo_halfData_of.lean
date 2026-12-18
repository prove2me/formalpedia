-- Prove2me | Theorems.hex_1a.hex_e6.Thm_GlobalTheory_HalfGeo_halfData_of
-- name    : GlobalTheory.HalfGeo.halfData_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:16:04.58167+00:00
-- url     : https://prove2.me/theorems/1ae6d4ae-e064-5e61-9c86-a426af66491c
-- title:
--   Half Geo: half Data of
-- statement:
--   The Half Geo construction uses the half Data of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfDataAdelicMetricPrime.lean#L202-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfDataAdelicMetricPrime.lean#L202-L264

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplitStatement
import Definitions.hex_13.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointTorsionSplitStatement
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExistsStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_00.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixResultStatement
import Definitions.hex_ad.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismResultStatement
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionResultStatement
import Definitions.hex_69.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpectralResultStatement
import Definitions.hex_25.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResultStatement
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsResultStatement
import Definitions.hex_55.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingResultStatement
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResultStatement
import Definitions.hex_b7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineDegreeStatement
import Definitions.hex_e7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearityResultStatement
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernelStatement
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullResultStatement
import Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFullStatement
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvergenceResultStatement
import Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResultStatement
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestResultOfPointStatement
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleResultStatement
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfDataAdelicMetricPrime
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HalfGeo.halfData_of (hChart : ChartSt) (hTest : TestSt) (hConv : ConvSt)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
    [IsLocallyNoetherian X] {t : SAB H X} (hX : X.IsSeparated) {F : Type} [Field F] [NumberField F] {Y : Var F}
    {C : CxSt F} {g : ℕ} (A : Fin g → Adl C Y) (p : ℕ) [hp : Fact p.Prime] (V : Cover Y) (ρ' : V.X ⟶ X) (ρ : Y.X ⟶ X)
    (hρ : V.j ≫ ρ' = V.π ≫ ρ) {u₀ : Fin g → (Sp (DualNumber Y.Fn) ⟶ t.G.left)}
    {f : ∀ y : Y.X, Fin g → (Sp (DualNumber (Y.X.presheaf.stalk y)) ⟶ t.G.left)} {d : Y.X → Fin g → Y.Fnˣ}
    (hf : IsFlagFrame t ρ u₀ f d) (W : Y.X.Opens) (hW : genericPoint Y.X ∈ W) (L : Fin g → LB V.X) (m : ℕ) (hm : 0 < m)
    (hLB : ∀ i, (L i).IsLB)
    (hL : ∀ i, NormsAt V (L i) p ⊤ (fun y => genAt (A i).D y ^ m) fun v e y => m * (A i).lg v e y)
    (hu : ∀ i y, UnitAt y (genAt (A i).D y * d y i))
    (hlg : ∀ i v, resP v = p → ∀ e y, (A i).lg v e y =
      Real.log (e.w (valAt y.1 (genAt (A i).D (below y.1) * d (below y.1) i))) + stepLog t ρ f p i v e y)
    (ch : Fin (g + g) → ∀ y : Sp ↥(intO ℂ_[p]) ⟶ V.X, TorsChar t (y ≫ ρ') (p ^ 2))
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (hJ : IsUnit J.det) (hG : ∀ y, Gens fun m => ch m y)
    (hD : ∀ (U : V.X.Opens) (hU : IsAffineOpen U) (n : ℕ) (e : Fin n → (Sp (DualNumber Γ(V.X, U)) ⟶ t.G.left)),
      IsTanBasis t (R := Γ(V.X, U)) (hU.fromSpec ≫ ρ') e → ∃ h : Fin (g + g) → Fin n → Γ(V.X, U), ChartDlog ch hU e h)
    (hI : ∀ (k : AlgebraicClosure F →+* ℂ_[p]) (y : AlgPt Y) (z : Sp (AlgebraicClosure F) ⟶ V.G), below y.1 ∈ W →
      z ≫ V.π = y.1 → ∀ yO : Sp ↥(intO ℂ_[p]) ⟶ V.X, spMap (intO ℂ_[p]).subtype ≫ yO = spMap k ≫ z ≫ V.j →
      Isotropic (fun m => ch m yO) J) : HalfDataC A p := by sorry
