-- Prove2me | Theorems.hex_33.hex_3c.Thm_GlobalTheory_AbelianStatement_main
-- name    : GlobalTheory.AbelianStatement.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:07:19.938862+00:00
-- url     : https://prove2.me/theorems/333ce7a7-089e-5938-8114-9a5abd244316
-- title:
--   Abelian Statement: main
-- statement:
--   The Abelian Statement construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsMore.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsMore.lean#L7-L49

import Mathlib
import Definitions.hex_1b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbelianStatement
open Module

theorem GlobalTheory.AbelianStatement.main {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module (LaurentSeries k) V]
    [Module (PowerSeries k) V] [IsScalarTower (PowerSeries k) (LaurentSeries k) V]
    {W : Type} [AddCommGroup W] [Module (LaurentSeries k) W] [Module (PowerSeries k) W]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) W]
    (f : W →ₗ[LaurentSeries k] V) {N : Submodule (PowerSeries k) V} (hN : N.FG) :
    ∃ (m : ℕ) (b : Fin m → V),
      LinearIndependent (LaurentSeries k)
        ((⇑(Submodule.mkQ (LinearMap.range f)) : V → V ⧸ LinearMap.range f) ∘ b) ∧
      ∀ y ∈ N, ∃ (a : Fin m → PowerSeries k) (x : W),
        (f : W → V) x ∈ N ∧ y = ∑ j : Fin m, a j • b j + (f : W → V) x := by sorry
