-- Prove2me | solution 2 for GlobalTheory.PartDims.unitary_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:35.77262+00:00
-- url     : https://prove2.me/submissions/9c3993af-a239-4015-9bcf-b07177fe6c7d

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameterStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquivStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffRealStatement
import Definitions.hex_8b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRankStatement
import Definitions.hex_0a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEqStatement
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormsEqKilledByGroupAlgebraStatement
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeHeckeKilledCorrespondMatchingIsoStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevelsStatement
import Definitions.hex_2f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugateStatement
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqualStatement
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometryStatement
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFramesStatement
import Definitions.hex_5d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMulRight
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_41.hex_c6.Thm_GlobalTheory_PartDims_mem_levi_flag_of_mem_parabolic
import Theorems.hex_47.hex_6d.Thm_GlobalTheory_PartDims_mult_le
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_PartDims_mem_hPart
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_PartDims_rank_weight_component_eq
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_34.Thm_GlobalTheory_CuspMult_EqCut_mem_hPart
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_6d.hex_75.Thm_GlobalTheory_T_hecke_eigenvalue_at_base_frame
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.PartDims
theorem _root_.solution (h : R.Char F) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) {Sg : Pl0 → ℂ[X]} {x : MMap (R.MW i σ)}
    (hx : x ∈ R.Wall i σ) (h0 : x ≠ 0)
    (hh : x ∈ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg) {P : Pl0} (hP : P ∈ A.ok A.μ0)
    (a : ℕ → ℂ) (ha : ∀ k, a k = (Sg P).coeff k / ((-1) ^ k * (A.q P : ℂ) ^ (k * (k - 1) / 2))) :
    a D.R.r ≠ 0 ∧ ∀ k ≤ D.R.r, star (a k) * a D.R.r = a (D.R.r - k) := by
  obtain ⟨c, hc⟩ := h.lev.βW i
  obtain ⟨-, p2, p3, p4⟩ := places h hP
  obtain ⟨hinj, hr, hip⟩ := h.models.HW i σ
  obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (R.HW i σ).e := hr.symm ▸ hx
  have hy : y ≠ 0 := fun e => h0 (by rw [e, map_zero])
  have hne : ipM (R.MW i σ) (R.νW i) (R.fdW i) ((R.HW i σ).e y) ((R.HW i σ).e y) ≠ 0 := by
    intro e
    have := hip y y
    unfold ipAt at this
    rw [e, mul_zero, inner_self_eq_zero] at this
    exact hy this
  have hm : (R.HW i σ).e y ∈ Mult R.θ (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv) : Set (GA D (Wc D i))) (fun _ => 1) :=
    mult_le R.θ _ (fun k hk => ⟨hk, (mem_levi_flag_of_mem_parabolic (L := R.datWp i R.triv) rfl rfl R.triv hk).2.2⟩) hx
  have := GlobalTheory.T.hecke_eigenvalue_at_base_frame R.θ (R.MW i σ) (R.βW i) (R.ΛW i) _ (R.datWp i R.triv) (R.pl P) (R.νW i) (R.fdW i) a _
    (h.models.νW i).1.1 (h.models.νW i).2 hc (p2 c)
    (fun P' hP' => p3 P' (hP'.resolve_right (Finset.notMem_empty _))) p4 hm hne
    (fun k hk α Rs h1 h2 => by rw [ha]; exact mem_hPart.1 hh P hP k hk α Rs h1 h2)
  rwa [rank_weight_component_eq] at this
end GlobalTheory.PartDims
