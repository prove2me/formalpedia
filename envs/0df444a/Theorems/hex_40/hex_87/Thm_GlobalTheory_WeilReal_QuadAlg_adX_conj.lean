-- Prove2me | Theorems.hex_40.hex_87.Thm_GlobalTheory_WeilReal_QuadAlg_adX_conj
-- name    : GlobalTheory.WeilReal.QuadAlg.adX_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:43:51.701209+00:00
-- url     : https://prove2.me/theorems/40879a8a-3694-5ba3-a3c8-7a6728d5729a
-- title:
--   Quad Alg: ad X conj
-- statement:
--   The Quad Alg construction uses the ad X conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L266-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L266-L274

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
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
variable {m n : ℕ}
variable {sS BS XS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT : Matrix (Fin m) (Fin m) ℂ} {pS pT : ℕ}

theorem GlobalTheory.WeilReal.QuadAlg.adX_conj (hS : IsUnit BS.det) (hT : IsUnit BT.det) (W : Matrix (Fin m) (Fin n) ℂ) :
    adX XS XT (BT * W * BS⁻¹) = BT * ((BT⁻¹ * XT * BT) * W - W * (BS⁻¹ * XS * BS)) * BS⁻¹ := by sorry
