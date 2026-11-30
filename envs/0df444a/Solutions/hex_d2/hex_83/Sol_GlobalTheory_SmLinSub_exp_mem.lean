-- Prove2me | solution 1 for GlobalTheory.SmLinSub.exp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:19.760558+00:00
-- url     : https://prove2.me/submissions/83e0f6fa-d93f-436e-b43e-cabae10d6a86

import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_bc.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_DenseWeakVectors
import Definitions.hex_c8.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_Garding
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_43.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_ExpSup
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Theorems.hex_a5.hex_70.Thm_GlobalTheory_SmLinSub_lie_smulR
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Set Metric
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.SmLinSub
open Formalism.MainNotions.S GlobalTheory.Ell
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SmLinSub
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieOf G) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Formalism.QuantumDeterminants.UH G :=
  CCRuleCW.exp_mem_UH G (t • X) (lie_smulR t hX)
end GlobalTheory.SmLinSub
