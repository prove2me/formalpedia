-- Prove2me | solution 1 for GlobalTheory.ArLieBase.isEigBasis_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:11:21.391487+00:00
-- url     : https://prove2.me/submissions/fd18cedd-af2f-4073-bbf3-419e32c0e49c

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_9f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationIdentity
import Theorems.hex_26.hex_e0.Thm_Formalism_L2_Pj_tanLinG
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_4e.hex_9c.Thm_GlobalTheory_FrameTangent_isCombAtG_iff
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8d.hex_3d.Thm_GlobalTheory_IntAdeleComplete_exists_comb
import Theorems.hex_4d.hex_21.Thm_GlobalTheory_KS_EndClass_comb_unique
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_1a.hex_8c.Thm_GlobalTheory_Reg_ReframeEx_comb_unique
import Theorems.hex_c8.hex_f3.Thm_GlobalTheory_Reg_VecComb_comb_unique
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_84.hex_33.Thm_GlobalTheory_SecLimit_exists_comb
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_15.hex_38.Thm_GlobalTheory_TanBasisLocal_comb_unique
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_ThetaToObj_exists_comb
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_UU_ExpTotal_exists_comb
import Theorems.hex_19.hex_be.Thm_GlobalTheory_UU_SchurComp_exists_comb
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_df.hex_e9.Thm_GlobalTheory_ZH_AbPol_exists_comb
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ArLieBase
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz] {β : Oz →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {K : Type} [CommRing K] (φ : c.F →+* K) (y : Sp K ⟶ Z.X) (τ : E →+* ℂ) {m : ℕ} (u w : Fin m → (Sp (DualNumber K) ⟶ Z.t.G.left)) (P Q : Matrix (Fin m) (Fin m) K), IsEigBasis Z φ y τ u → (∀ a, IsCombAtG Z.t y u (fun b => P a b) (w a)) → Q * P = 1 → IsEigBasis Z φ y τ w := by
  intro E _ _ _ H Dw l Xo c Oz _ β Z K _ φ y τ m u w P Q hu hw hQP
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have ht : ∀ j, IsTanAtG Z.t y (u j) := fun j => (hu.1 j).1
  have hwt : ∀ j, IsTanAtG Z.t y (w j) := fun j => Guard.comb_tan ht (hw j)
  have hw' : ∀ a, IsCombAtG Z.t y u (fun b => P.transpose b a) (w a) := hw
  refine ⟨fun i => ⟨hwt i, fun a => ?_⟩, fun v hv => ?_⟩
  · rw [← (Formalism.L2.Pj.isCombAtG_iff Z.t _ (fun j => Formalism.L2.Pj.ovT (ht j)) _ _).1 (hw i)]
    have := Z.t.act.hom a
    exact congrArg (fun f => f.left) (Formalism.L2.Pj.combT_eig _ (fun j => Formalism.L2.Pj.ovT (ht j)) (Z.t.act.act a) _
      (fun j => Over.OverMorphism.ext ((hu.1 j).2 a)) _)
  · obtain ⟨b, hb, hb'⟩ := hu.2 v hv
    refine ⟨Q.transpose.mulVec b, ?_, fun d hd => ?_⟩
    · obtain ⟨v', -, h2⟩ := Guard.exists_comb hwt (Q.transpose.mulVec b)
      have h3 := Formalism.L2.Pj.tanLinG u ht w P.transpose _ v' hw' h2
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQP, Matrix.transpose_one, Matrix.one_mulVec] at h3
      exact Guard.comb_unique ht h3 hb ▸ h2
    · rw [← hb' _ (Formalism.L2.Pj.tanLinG u ht w P.transpose d v hw' hd), Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPQ,
        Matrix.transpose_one, Matrix.one_mulVec]
end GlobalTheory.ArLieBase
