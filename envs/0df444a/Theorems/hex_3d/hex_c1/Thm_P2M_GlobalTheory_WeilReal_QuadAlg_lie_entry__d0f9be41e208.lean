-- Prove2me | Theorems.hex_3d.hex_c1.Thm_P2M_GlobalTheory_WeilReal_QuadAlg_lie_entry__d0f9be41e208
-- name    : P2M_GlobalTheory_WeilReal_QuadAlg_lie_entry__d0f9be41e208
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:37.415905+00:00
-- url     : https://prove2.me/theorems/3dc1f1b2-93df-58ad-9b36-52de68e7bae1
-- title:
--   P2 M Global Theory Weil Real Quad Alg lie entry  d0f9be41e208: P2 M Global Theory Weil Real Quad Alg lie entry  d0f9be41e208
-- statement:
--   The P2 M Global Theory Weil Real Quad Alg lie entry  d0f9be41e208 construction uses the P2 M Global Theory Weil Real Quad Alg lie entry  d0f9be41e208 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L177-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L177-L192

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilReal GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Fock.Sk GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators

theorem P2M_GlobalTheory_WeilReal_QuadAlg_lie_entry__d0f9be41e208 {k : ℕ} {G B X : Matrix (Fin k) (Fin k) ℂ} {ε : Fin k → Bool} (hB : IsUnit B.det)
    (hG : Bᴴ * G * B = Formalism.REAL.Jm ε) (hX : Xᴴ * G + G * X = 0) (a b : Fin k) :
    conj ((B⁻¹ * X * B) a b) = -(sgn (ε a) * sgn (ε b)) * (B⁻¹ * X * B) b a := by sorry

alias «GlobalTheory».«WeilReal».«QuadAlg».«lie_entry'» := P2M_GlobalTheory_WeilReal_QuadAlg_lie_entry__d0f9be41e208
