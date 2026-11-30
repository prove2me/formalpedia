-- Prove2me | Theorems.hex_1e.hex_52.Thm_Formalism_FourierDecayAlt_P_S6x5_mem_twLat
-- name    : Formalism.FourierDecayAlt.P.S6x5.mem_twLat
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:19:22.08815+00:00
-- url     : https://prove2.me/theorems/1e52a5ec-5bac-450d-8239-ff41274abd77
-- title:
--   S6x5: mem tw Lat
-- statement:
--   The S6x5 construction uses the mem tw Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TwistedIsRealOrderLattice.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TwistedIsRealOrderLattice.lean#L148-L157

import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S6x5
open Formalism.FourierDecayAlt.S6
open NumberField NumberField.IsCMField Module MeasureTheory
open scoped nonZeroDivisors

theorem Formalism.FourierDecayAlt.P.S6x5.mem_twLat (E : Type) [Field E] [NumberField E] [IsCMField E] (A B : FI E) (s : ℕ) (t : E) :
    t ∈ twLat E A B s ↔ t ∈ A ∧ t - (-1) ^ s * complexConj E t ∈ B := by sorry
