-- Prove2me | solution 1 for GlobalTheory.T.zeta_sub_one_mem_span_galois_differences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:34:41.714294+00:00
-- url     : https://prove2.me/submissions/032068ec-fb91-4b96-9f94-a1ba0a9359c5

import Mathlib
import Definitions.hex_ad.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSubOneMemSpanGaloisDifferences
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_61.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSubOneMemSpanGaloisDifferencesStatement
import Theorems.hex_e3.hex_69.Thm_GlobalTheory_KumIdeal_zeta_sub_one_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (n : ℕ) (r : Ω), IsInt p r → (∀ h ∈ Hinf T, ∃ i : ℕ, h r = T.ζ n ^ i * r) →
  ∀ j : ℕ, 1 ≤ j → ∀ g ∈ Hinf T, g r ≠ r →
  T.ζ j - 1 ∈ Submodule.span (FixI (Hfix T r)) {y : Ω | ∃ x ∈ FixI (Hfix T r), y = g x - x} := by
  first | exact @GlobalTheory.KumIdeal.zeta_sub_one_mem_span | exact GlobalTheory.KumIdeal.zeta_sub_one_mem_span | (intros; apply GlobalTheory.KumIdeal.zeta_sub_one_mem_span <;> assumption)
end _root_.GlobalTheory.T
