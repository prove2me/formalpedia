-- Prove2me | solution 1 for GlobalTheory.UAut.mem_support_wordMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:11.755626+00:00
-- url     : https://prove2.me/submissions/f7028f31-9a64-4dfe-a3e6-16ca8b348fdd

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.UAut
theorem _root_.solution {w z : List (ℝ → GAd σ J) →₀ ℂ} {m : List (ℝ → GAd σ J)} (hm : m ∈ (wordMul w z).support) :
    ∃ l ∈ w.support, ∃ l' ∈ z.support, m = l ++ l' := by
  classical
  obtain ⟨l, hl, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hm)
  obtain ⟨l', hl', h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h1)
  exact ⟨l, hl, l', hl', Finset.mem_singleton.1 (Finsupp.support_single_subset h2)⟩
end GlobalTheory.UAut
