-- Prove2me | solution 1 for GlobalTheory.ZV.Example.sectionsFinDim_lbPow_O1_projSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:35:48.671233+00:00
-- url     : https://prove2.me/submissions/4262a6b5-6fd0-4b3e-96bb-405a283653c3

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ed.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_H0IsIffNonemptyLinearEquiv
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_10.hex_a8.Thm_GlobalTheory_ProjSpace_Model_exists_formSec
import Theorems.hex_82.hex_23.Thm_GlobalTheory_ProjSpace_formOn_chart_inj
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZV
variable {K : Type} [Field K] {X Y : Scheme.{0}}
open GlobalTheory.ZV.Example
open GlobalTheory.ProjSpace MvPolynomial
namespace GlobalTheory.ZV.Example
theorem _root_.solution (N e : ℕ) : SectionsHaveFiniteDimension (PSpace.str K (N + 1)) (lbPow (O1 K (N + 1)) e)
    (Module.finrank K (homogeneousSubmodule (Fin (N + 2)) K e)) := by
  haveI : Module.Finite K (homogeneousSubmodule (Fin (N + 2)) K e) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
  let b := Module.finBasis K (homogeneousSubmodule (Fin (N + 2)) K e)
  refine ⟨fun i => formSec e (b i).1 (b i).2, fun t => ?_⟩
  obtain ⟨f, hf, rfl⟩ := ProjSpace.Model.exists_formSec e t
  have key : ∀ (a : _ → K) j, ∑ i, constFn (PSpace.str K (N + 1)) _ (a i) * (formSec e (b i).1 (b i).2).f j =
      (formSec e (∑ i, a i • b i).1 (∑ i, a i • b i).2).f j := fun a j => by
    erw [formSec_f, formOn_eq_aeval]
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [formSec_f, formOn_eq_aeval]
    rw [Submodule.coe_smul, map_smul, Algebra.smul_def]
    rfl
  refine ⟨b.repr ⟨f, hf⟩, fun j => ?_, fun a ha => ?_⟩
  · rw [key]
    simp only [b.sum_repr]
  · have h := (ha fun _ => (0 : Fin (N + 2))).trans (key a _)
    have h' := congrArg (resG _ (On_U K (N + 1) e fun _ => 0).ge) h
    have : (⟨f, hf⟩ : homogeneousSubmodule (Fin (N + 2)) K e) = ∑ i, a i • b i :=
      Subtype.ext ((formOn_chart_inj K (N + 1) 0 hf (∑ i, a i • b i).2).1 h')
    rw [this]
    ext i
    simp [Finsupp.single_apply]
end GlobalTheory.ZV.Example
