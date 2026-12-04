-- Prove2me | Theorems.hex_37.hex_9e.Thm_PositivityTheory_Sph_M2_GenB_un_mem
-- name    : PositivityTheory.Sph.M2.GenB.un_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:17:34.339051+00:00
-- url     : https://prove2.me/theorems/379ebf9b-c272-5398-9a80-701a83219d11
-- title:
--   Gen B: un mem
-- statement:
--   The Gen B construction uses the un mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGL.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGL.lean#L64-L73

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_15.hex_7a.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.GenB
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L} {m : ℕ}

theorem PositivityTheory.Sph.M2.GenB.un_mem {X : Matrix (Fin m) (Fin m) L} (h : X.map c = -Xᵀ) : un X ∈ PW L c m := by sorry
