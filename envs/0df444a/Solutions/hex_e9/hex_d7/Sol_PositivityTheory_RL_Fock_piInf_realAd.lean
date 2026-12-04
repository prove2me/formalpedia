-- Prove2me | solution 1 for PositivityTheory.RL.Fock.piInf_realAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:53.462733+00:00
-- url     : https://prove2.me/submissions/0cec152f-9bf7-4210-9bf6-6a31b7d06638

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_81.hex_1e.Thm_PositivityTheory_RL_Fock_emb_evI
import Theorems.hex_84.hex_43.Thm_PositivityTheory_RL_Fock_piInf_algebraMap
import Theorems.hex_67.hex_64.Thm_PositivityTheory_RL_Fock_evI_realAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.RL.Fock
theorem _root_.solution (hF : IsTotallyReal F) {w : InfinitePlace F} (τ : EmbOver E w) (t : ℝ) (z : AE F E) :
    piInf τ (realAd F t • z) = t * piInf τ z := by
  rw [Algebra.smul_def, map_mul, piInf_algebraMap, emb_evI _ (IsTotallyReal.isReal w), evI_realAd]
  rfl
end PositivityTheory.RL.Fock
