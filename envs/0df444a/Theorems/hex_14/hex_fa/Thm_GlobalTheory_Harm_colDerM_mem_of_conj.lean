-- Prove2me | Theorems.hex_14.hex_fa.Thm_GlobalTheory_Harm_colDerM_mem_of_conj
-- name    : GlobalTheory.Harm.colDerM_mem_of_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:15:31.232169+00:00
-- url     : https://prove2.me/theorems/14fa04bf-b4db-499f-9153-cf6bf8d9461e
-- title:
--   Harm: col Der M mem of conj
-- statement:
--   The Harm construction uses the col Der M mem of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L371-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L371-L386

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.Harm.colDerM_mem_of_conj (W : Submodule ℂ (Poly ℂ T p q κ))
    (hW : ∀ g : T → GL κ ℂ, (∀ t, (g t : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ) →
      ∀ w ∈ W, colActHom g w ∈ W) (t : T) (g₀ : GL κ ℂ)
    (hg₀ : (g₀ : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ) (X : Matrix κ κ ℂ)
    (hX : ∀ w ∈ W, colDerM t X w ∈ W) :
    ∀ w ∈ W, colDerM t ((g₀ : Matrix κ κ ℂ) * X * ((g₀⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)) w ∈ W := by sorry
