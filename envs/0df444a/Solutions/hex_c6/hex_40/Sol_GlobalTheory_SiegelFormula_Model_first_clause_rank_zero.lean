-- Prove2me | solution 1 for GlobalTheory.SiegelFormula.Model.first_clause_rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:07:10.235711+00:00
-- url     : https://prove2.me/submissions/9ad3e136-2ad7-41da-983a-f07c90ac3644

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_SiegelFormula_Model_exists_evalSeminorm
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
variable {D : D7}
namespace GlobalTheory.SiegelFormula.Model
theorem _root_.solution (A B : HSp D) (hB : B.rank = 0) (m : Measure (GA D B)) [m.IsHaarMeasure] (d : ℕ)
    (ε : Module.Basis (Fin d) D.host.F D.host.E) :
    ∃ ν : Seminorm ℂ (WeilM.schA D.host.F (Fin B.rank × Fin A.rank × Fin d)), IsContSeminorm ν ∧
      ∀ φ : WeilM.schA D.host.F (Fin B.rank × Fin A.rank × Fin d),
        absThetaInt B m (φ.1 ∘ coord ε) ≤ ENNReal.ofReal (ν φ) := by
  have : IsEmpty (Fin B.rank) := by rw [hB]; infer_instance
  obtain ⟨ν, h1, h2⟩ := exists_evalSeminorm (F := D.host.F) (κ := Fin B.rank × Fin A.rank × Fin d) 0
    (autMeasure B m Set.univ).toNNReal
  refine ⟨ν, h1, fun φ => le_of_eq ?_⟩
  have h3 : descend (GQ B) (absTheta B (φ.1 ∘ coord ε)) = fun _ => ‖φ.1 0‖ₑ := funext fun q => by
    have hs : Subsingleton (Matrix (Fin B.rank) (Fin A.rank) D.host.E) := ⟨fun x y => Matrix.ext fun i => isEmptyElim i⟩
    rw [AutomorphicL2Unitary.descend, absTheta, tsum_eq_single 0 fun b hb => (hb (Subsingleton.elim _ _)).elim]
    exact congrArg (fun z => ‖φ.1 z‖ₑ) (funext fun p => isEmptyElim p.1)
  rw [absThetaInt, h3, lintegral_const, h2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toNNReal (measure_ne_top _ _), ofReal_norm, mul_comm]
end GlobalTheory.SiegelFormula.Model
