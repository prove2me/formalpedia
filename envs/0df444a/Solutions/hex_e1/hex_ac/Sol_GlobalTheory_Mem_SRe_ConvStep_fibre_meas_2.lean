-- Prove2me | solution 2 for GlobalTheory.Mem.SRe.ConvStep.fibre_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:18.418558+00:00
-- url     : https://prove2.me/submissions/666ec95b-46d2-49de-9bd4-8821e2947453

import Mathlib
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_87.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalActIntertwines
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EvalConvGroupAlg
import Theorems.hex_ee.hex_2f.Thm_GlobalTheory_Mem_SRe_ConvStep_fibre_iff
import Theorems.hex_0f.hex_cd.Thm_GlobalTheory_Mem_SRe_ConvStep_kg_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.ConvStep
variable {D : D7}
namespace GlobalTheory.Mem.SRe.ConvStep
theorem _root_.solution (X : HidaSetting D) {red : X.B.I.Gf → G0g D.nd} (hr : IsRedHom X red) {s : X.B.I.Gf}
    (hs : s ∈ X.B.I.Kset) :
    MeasurableSet {x | x ∈ X.B.I.Kset ∧ red x = red s} ∧
      X.B.μf {x | x ∈ X.B.I.Kset ∧ red x = red s} = X.B.μf (X.B.I.Kg X.B.g) := by
  have e : {x | x ∈ X.B.I.Kset ∧ red x = red s} = (fun x => s⁻¹ * x) ⁻¹' (X.B.I.Kg X.B.g) := by
    ext x; exact fibre_iff X hr hs x
  rw [e]
  refine ⟨((kg_open X).preimage (continuous_mul_left s⁻¹)).measurableSet, ?_⟩
  exact measure_preimage_mul X.B.μf s⁻¹ _
end GlobalTheory.Mem.SRe.ConvStep
