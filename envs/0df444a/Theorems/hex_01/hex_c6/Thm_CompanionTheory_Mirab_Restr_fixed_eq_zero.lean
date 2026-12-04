-- Prove2me | Theorems.hex_01.hex_c6.Thm_CompanionTheory_Mirab_Restr_fixed_eq_zero
-- name    : CompanionTheory.Mirab.Restr.fixed_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:35.01805+00:00
-- url     : https://prove2.me/theorems/01c6c2d7-e3c3-598c-809e-dac4b1b38c11
-- title:
--   Restr: fixed eq zero
-- statement:
--   The Restr construction uses the fixed eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/MirabolicRestriction/MirabolicInduction/CuspidalRestrictsToInduced.lean#L37-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/MirabolicRestriction/MirabolicInduction/CuspidalRestrictsToInduced.lean#L37-L83

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_58.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalWhittaker
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_4c.hex_32.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_IndFacts
import Definitions.hex_87.hex_3b.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_CuspidalRestrictsToInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory CompanionTheory.Mirab CompanionTheory.Mirab.Restr
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {N : ℕ}

theorem CompanionTheory.Mirab.Restr.fixed_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin N) k) V)
    (h : GlobalTheory.FiniteGL.IsCuspidal ρ) (s : ℕ) (b : Fin N → Fin s) (hb : Function.Surjective b) (hs : 2 ≤ s)
    (v : V) (hv : ∀ u ∈ Formalism.IrreducibleCountingLemmas.TYPES.unip k b, ρ u v = v) : v = 0 := by sorry
