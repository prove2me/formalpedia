-- Prove2me | solution 1 for GlobalTheory.ColParam.e_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:13.978489+00:00
-- url     : https://prove2.me/submissions/caef1e07-bb26-4d7f-82c3-624e732f7e47

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeights
import Theorems.hex_fe.hex_c2.Thm_GlobalTheory_ColParam_be
import Theorems.hex_7e.hex_fc.Thm_GlobalTheory_ColParam_eb
import Theorems.hex_fd.hex_12.Thm_GlobalTheory_ForcedWeights_be
import Theorems.hex_dc.hex_df.Thm_GlobalTheory_ForcedWeights_eb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColParam
open GlobalTheory.Grid Finset
variable (D : D7) (τ : D.what₂.Tau)
local notation "Γ" => grid D τ
namespace GlobalTheory.ColParam
theorem _root_.solution {l l' : ℕ} (h1 : 1 ≤ l) (h : l < l') (h2 : l' ≤ D.R.m) : (D.R.t : ℚ) + 3 + (Γ).e l ≤ (Γ).e l' := by
  induction l', h using Nat.le_induction with
  | base =>
    linarith [be D τ (l := l + 1) (by omega) h2, eb D τ h1 h2]
  | succ n hn ih =>
    have := ih (by omega)
    have e1 := be D τ (l := n + 1) (by omega) h2
    have e2 := eb D τ (l := n) (by omega) h2
    have : (0 : ℚ) ≤ D.R.t := by positivity
    linarith
end GlobalTheory.ColParam
