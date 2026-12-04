-- Prove2me | Theorems.hex_0b.hex_b6.Thm_GlobalTheory_WeilReal_QuadAlg_sum_eq
-- name    : GlobalTheory.WeilReal.QuadAlg.sum_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:06.299772+00:00
-- url     : https://prove2.me/theorems/0bb64c6d-bddf-5edd-9157-573f0f298eff
-- title:
--   Quad Alg: sum eq
-- statement:
--   The Quad Alg construction uses the sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L118-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L118-L146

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
variable {κ σ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq σ]

theorem GlobalTheory.WeilReal.QuadAlg.sum_eq (e : κ → σ) (he : Function.Injective e) (p : κ → Prop) [DecidablePred p] (A : Matrix κ κ ℂ)
    (hA : ∀ k l, conj (A k l) = (if (p k ↔ p l) then -A l k else A l k)) (P : MvPolynomial σ ℂ) :
    ∑ k, ∑ l, C (A k l) * wOp e p k (vOp e p l P) =
      ∑ k, ∑ l, gT e p A P k l - ∑ k, (if p k then 0 else C (A k k) * P) := by sorry
