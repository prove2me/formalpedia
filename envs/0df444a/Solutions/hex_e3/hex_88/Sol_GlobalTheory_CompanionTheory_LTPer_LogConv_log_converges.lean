-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogConv.log_converges
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:43:34.766869+00:00
-- url     : https://prove2.me/submissions/822db308-7dcb-4050-bf4c-daa1496aff6f

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTends
import Theorems.hex_21.hex_c8.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_iter
import Theorems.hex_f2.hex_f2.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_diff
import Theorems.hex_5f.hex_42.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_level_limit
import Theorems.hex_db.hex_fa.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogConv
variable {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {J : Ideal B}
variable {F : ℕ → Ideal B}
namespace GlobalTheory.CompanionTheory.LTPer.LogConv
theorem _root_.solution : ∀ {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}, PerEnv S F ϖ → ∀ (ϖ' : B), ϖ * ϖ' = 1 → ∀ (q : ℕ), 2 ≤ q →
    ∀ Q ∈ S, (∃ M : ℕ, 0 < M ∧ Near S ϖ (F 1) 1 (Q ^ M)) →
      ∃ t, Tends S F ϖ (fun n => ϖ' ^ n * ltIter ϖ q n Q) t := by
  rintro B _ S F ϖ E ϖ' hu q hq Q hQ ⟨M, -, hN⟩
  refine glue E hu _ fun k => ?_
  obtain ⟨t, ht⟩ := level_limit E hu (fun n => ϖ' ^ n * ltIter ϖ q n Q) (M * k) (M * k)
    (near_diff E hu hq (near_iter E hq hQ hN k))
  exact ⟨M * k, t, ht⟩
end GlobalTheory.CompanionTheory.LTPer.LogConv
