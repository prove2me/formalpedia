-- Prove2me | Theorems.hex_02.hex_89.Thm_GlobalTheory_CompanionTheory_LTPer_Nonv_exists_ltIter_mem_one
-- name    : GlobalTheory.CompanionTheory.LTPer.Nonv.exists_ltIter_mem_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:37.087184+00:00
-- url     : https://prove2.me/theorems/0289fb39-2949-5308-a9db-dcc8d4954420
-- title:
--   Nonv: exists lt Iter mem one
-- statement:
--   The Nonv construction uses the exists lt Iter mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateIterateEventuallyZero.lean#L122-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateIterateEventuallyZero.lean#L122-L167

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_a9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateEventuallyZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Nonv
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.CompanionTheory.LTPer.Nonv.exists_ltIter_mem_one (ϖ' : B) (hϖ : ϖ * ϖ' = 1) (θ : B →+* C) (hθ : ∀ x, θ x = 0 ↔ x ∈ F 1)
    (hS : ∀ s ∈ S, ‖θ s‖ ≤ 1) (ha : ‖θ ϖ‖ < 1) (q : ℕ) (hq : 2 ≤ q) (Q : B) (hQ : Q ∈ S)
    (hQM : ∃ M : ℕ, 0 < M ∧ Near S ϖ (F 1) 1 (Q ^ M))
    (hT : Tends S F ϖ (fun n => ϖ' ^ n * ltIter ϖ q n Q) 0) : ∃ n, ltIter ϖ q n Q ∈ F 1 := by sorry
