-- Prove2me | Theorems.hex_1e.hex_e3.Thm_GlobalTheory_TwU_XiTwo_opU_map
-- name    : GlobalTheory.TwU.XiTwo.opU_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:16.788879+00:00
-- url     : https://prove2.me/theorems/1ee367fb-cc3d-5f18-95c0-0aae55030897
-- title:
--   Xi Two: op U map
-- statement:
--   The Xi Two construction uses the op U map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RepsOfEqImage.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RepsOfEqImage.lean#L33-L36

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_18.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRepsImage
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RepsOfEqImage
import Theorems.hex_22.hex_d1.Thm_GlobalTheory_TwU_KerMove_opU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.XiTwo
open Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [DecidableEq W]
  (H : Sesq V) (α : V → ℂ) (H₁ : Sesq W) (α₁ : W → ℂ) (T : V ≃+ W)
omit [DecidableEq W]

theorem GlobalTheory.TwU.XiTwo.opU_map (hH : ∀ x y, H₁ (T x) (T y) = H x y) (x : V) (e : W → ℂ) (z : V) :
    opU H₁ (T x) e (T z) = opU H x (fun v => e (T v)) z := by sorry
