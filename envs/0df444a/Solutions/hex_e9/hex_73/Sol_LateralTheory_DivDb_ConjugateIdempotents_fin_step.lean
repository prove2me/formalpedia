-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.fin_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:52:41.65528+00:00
-- url     : https://prove2.me/submissions/fd169fed-007b-43f0-8d2f-3466c0135be4

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
import Theorems.hex_33.hex_69.Thm_LateralTheory_DivDb_ConjugateIdempotents_right_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.ConjugateIdempotents
theorem _root_.solution {P Q α β : Mat C N} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hQ0 : Q ≠ 0)
    (hα : Q * α * P = α) (hβα : β * α = P) (hd : ∃ d : C, α * β = d • Q) (hα0 : α ≠ 0) :
    α * β = Q := by
  obtain ⟨d, hd⟩ := hd
  have hαP := right_p hP hα
  have e : (α * β) * (α * β) = α * β := by
    rw [mul_assoc, ← mul_assoc β, hβα, ← mul_assoc, hαP]
  rw [hd, smul_mul_smul_comm, hQ.eq] at e
  have hdd : d * d = d := smul_left_injective C hQ0 e
  have hne : d ≠ 0 := by
    rintro rfl
    apply hα0
    rw [zero_smul] at hd
    rw [← hαP, ← hβα, ← mul_assoc, hd, zero_mul]
  have : d = 1 := by
    have := mul_left_cancel₀ hne (hdd.trans (mul_one d).symm)
    exact this
  rw [hd, this, one_smul]
end LateralTheory.DivDb.ConjugateIdempotents
