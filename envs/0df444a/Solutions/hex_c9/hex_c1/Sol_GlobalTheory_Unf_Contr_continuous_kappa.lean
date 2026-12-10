-- Prove2me | solution 1 for GlobalTheory.Unf.Contr.continuous_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T12:19:07.884805+00:00
-- url     : https://prove2.me/submissions/4297cbd3-bdff-48bf-8245-4b9eb6692cea

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumProductCompatibilityStatement
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiContractedIsThetaFunEachVariaStatement
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMovPair
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepEqTwoThetaColumnLifts
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_MixModel_continuous_adj
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Contr
variable {D : D7}
namespace GlobalTheory.Unf.Contr
theorem _root_.solution {ρ : ℕ} {B : BesLev D ρ} {L' : HSp D} {ζ' : Fin L'.rank → D.host.E} (l : Link B L' ζ')
    (S : HSp D) : Continuous (l.κ S) := by
  unfold Link.κ GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.ofAdj
  have h1 : Continuous fun w : WO S L' => ((rat l.τ : Mx D B.L.rank L'.rank) ⬝ w : Mx D B.L.rank S.rank) :=
    continuous_const.matrix_mul continuous_id
  have h2 : Continuous fun w : WO S L' => (adj ((rat l.τ : Mx D B.L.rank L'.rank) ⬝ w) : Mx D S.rank B.L.rank) :=
    continuous_adj.comp h1
  have h3 : Continuous fun w : WO S L' =>
      (giA S ⬝ (adj ((rat l.τ : Mx D B.L.rank L'.rank) ⬝ w) ⬝ gA B.L) : Mx D S.rank B.L.rank) :=
    continuous_const.matrix_mul (h2.matrix_mul continuous_const)
  exact h3.const_smul (incA D (-D.host.xi0⁻¹))
end GlobalTheory.Unf.Contr
