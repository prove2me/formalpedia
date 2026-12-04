-- Prove2me | Theorems.hex_12.hex_96.Thm_Formalism_L2_S_Pv_TauS_sub_one_spanLt
-- name    : Formalism.L2.S.Pv.TauS.sub_one_spanLt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:54.291804+00:00
-- url     : https://prove2.me/theorems/12963509-8d64-5287-9739-3b0e1e644354
-- title:
--   Tau S: sub one span Lt
-- statement:
--   The Tau S construction uses the sub one span Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L49-L60

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.TauS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n r : ℕ} (ε : Fin n → Bool) {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ}

theorem Formalism.L2.S.Pv.TauS.sub_one_spanLt {g : Matrix (Fin n) (Fin n) ℂ} (hg : InS e z g) (k : ℕ) :
    ∀ u ∈ spanLt e (k + 1), (g - 1) *ᵥ u ∈ spanLt e k := by sorry
