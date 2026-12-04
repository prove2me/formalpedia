-- Prove2me | solution 1 for GlobalTheory.ChainScalar.top_eq_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:23.530246+00:00
-- url     : https://prove2.me/submissions/a9e8cf1e-191b-4f63-ad6e-617820bb1bfa

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslat
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Theorems.hex_23.hex_76.Thm_GlobalTheory_ChainScalar_ip_unique
import Theorems.hex_7d.hex_cf.Thm_GlobalTheory_ChainScalar_eq_adjoint_of_inner
import Theorems.hex_8c.hex_fa.Thm_GlobalTheory_ChainScalar_e_mem_EE
import Theorems.hex_15.hex_91.Thm_GlobalTheory_ChainScalar_schurConstant_goodRow_projector_invariant
import Theorems.hex_c3.hex_bb.Thm_GlobalTheory_ChainScalar_isInnerProduct_zero_iff_isMultiplicityInner
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_ChainScalar_mem_mult0
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_ChainScalar_top_dn
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8c.hex_a8.Thm_GlobalTheory_SchurPolar_isMultiplicityInner_inner
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainScalar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
open GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars
namespace GlobalTheory.ChainScalar
theorem _root_.solution (hM : R.IsModels) (hT : R.chain_Th) (hS : GlobalTheory.Hk3.SchurAll R) (t : T) {u : R.HE.H} (hu : u ≠ 0)
    {x : MMap (R.MY (D.R.m - 1))} (l : Lifts (R := R) t (R.HE.e u) (D.R.m - 1) x) {X : (R.HX t).H} (hX : IsUpTop R t x X) :
    X = LinearMap.adjoint (R.Th t) u := by
  refine eq_adjoint_of_inner _ _ _ fun y => ?_
  have h0 := top_dn (R := R) t l hX y
  obtain ⟨z, hz, h1⟩ := h0
  have hz0 := mem_mult0 (R := R) t z
  have h2 := schurConstant_goodRow_projector_invariant (R := R) hM hS hu hz0 ((isInnerProduct_zero_iff_isMultiplicityInner (R := R) hM t (e_mem_EE (R := R) hM.HE u).1 hz0 _).1 h1)
  have h3 := GlobalTheory.SchurPolar.isMultiplicityInner_inner (R.MY 0) R.ν0 R.fd0 R.HE _ hM.HE u (R.Th t y)
  have e : R.HE.e (R.Th t y) = postOn (R.MY 0) R.e0 (PiTensorProduct.lift.symm z.1) :=
    (hT t y).trans (congrArg (fun w : SmT (R.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ) =>
      postOn (R.MY 0) R.e0 (PiTensorProduct.lift.symm w)) hz.symm)
  exact ip_unique _ ((congrArg (fun w => IsMultIP (R.MY 0) R.ν0 R.fd0 (R.HE.e u) w ⟪X, y⟫_ℂ) e).mpr h2) h3
end GlobalTheory.ChainScalar
