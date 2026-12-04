-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBE.hsInner_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:43:46.343069+00:00
-- url     : https://prove2.me/submissions/f47674e9-6db2-4fcd-afc9-0de08f794a8a

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_13.hex_1a.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_hsVec_cont
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.PBE
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {u v : ℕ → (Wq →L[ℂ] Wp)} {x y : Wq →L[ℂ] Wp}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => B.hsInner (u n) (v n)) atTop (𝓝 (B.hsInner x y)) := by
  show Tendsto (fun n => inner ℂ (B.hsVec (v n)) (B.hsVec (u n))) atTop (𝓝 (inner ℂ (B.hsVec y) (B.hsVec x)))
  have h1 : Tendsto (fun n => B.hsVec (v n)) atTop (𝓝 (B.hsVec y)) := (P.BetaSesquilinearity.hsVec_cont.tendsto y).comp hv
  have h2 : Tendsto (fun n => B.hsVec (u n)) atTop (𝓝 (B.hsVec x)) := (P.BetaSesquilinearity.hsVec_cont.tendsto x).comp hu
  exact h1.inner h2
end Formalism.FourierDecayAlt.P.PBE
