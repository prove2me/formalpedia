-- Prove2me | Theorems.hex_16.hex_b8.Thm_GlobalTheory_FrameB_thU_polDel
-- name    : GlobalTheory.FrameB.thU_polDel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:56:29.61594+00:00
-- url     : https://prove2.me/theorems/16b84043-088d-5ed3-80b9-3db6648912ad
-- title:
--   Frame B: th U pol Del
-- statement:
--   The Frame B construction uses the th U pol Del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L301-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L301-L326

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
  {U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc}
  {κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc}

theorem GlobalTheory.FrameB.thU_polDel (h : FrRel X Kc j U W κ) (hW : ∀ v s, (W v s).det ≠ 0) (hk : ∀ v s, κ v s ≠ 0)
    (hU : ∀ v s, IsUnit (U v s).det) (G : (X.Pj j).Xsp) (hG : GoodG X Kc j G) (hO : OddDeg X j G) :
    thU X Kc j U (polDel X Kc j G) =
      cD X Kc j (sS X Kc j κ * kN X Kc j W κ * (kD X Kc j W κ)⁻¹) * mapT X Kc j W (polDel X Kc j G) := by sorry
