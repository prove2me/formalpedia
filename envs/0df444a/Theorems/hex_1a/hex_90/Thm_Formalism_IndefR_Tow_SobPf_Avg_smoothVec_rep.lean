-- Prove2me | Theorems.hex_1a.hex_90.Thm_Formalism_IndefR_Tow_SobPf_Avg_smoothVec_rep
-- name    : Formalism.IndefR.Tow.SobPf.Avg.smoothVec_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:54.173534+00:00
-- url     : https://prove2.me/theorems/1a90b5e6-6c43-51e0-95a5-5f7a22239622
-- title:
--   Avg: smooth Vec rep
-- statement:
--   The Avg construction uses the smooth Vec rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAvg.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAvg.lean#L23-L35

import Definitions.hex_96.hex_36.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ContOnPIterAvgTerm
import Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Avg
variable {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup F]
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.IndefR.Tow.SobPf.Avg.smoothVec_rep {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det) {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hπ : IsGRep G π) {w : H} (hw : SmoothVec (lieG G) π w) {k : Fin n → Fin n → ℂ}
    (hk : Matrix.of k ∈ Formalism.QuantumDeterminants.UH G) : SmoothVec (lieG G) π (π (Matrix.of k) w) := by sorry
