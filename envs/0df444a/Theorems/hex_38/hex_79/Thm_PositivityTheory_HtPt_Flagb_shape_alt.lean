-- Prove2me | Theorems.hex_38.hex_79.Thm_PositivityTheory_HtPt_Flagb_shape_alt
-- name    : PositivityTheory.HtPt.Flagb.shape_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:49.381378+00:00
-- url     : https://prove2.me/theorems/3879d9c6-3346-58e9-93fc-39a9efd8df80
-- title:
--   Flagb: shape alt
-- statement:
--   The Flagb construction uses the shape alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L254-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L254-L305

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]

theorem PositivityTheory.HtPt.Flagb.shape_alt {r : ℕ} (b₀ : Fin r → L) (e : Fin r → Ω) (he : ∀ a, e a ≠ 0)
    (N : Submodule A (Module.Dual Ω L)) (c : Fin r → Ω) (hc : ∀ a, c a ≠ 0) (n : Module.Basis (Fin r) A N)
    (hn : ∀ i, (∀ j < i, (n i).1 (b₀ j) = 0) ∧ (n i).1 (b₀ i) = (c i * e i)⁻¹) :
    ∃ bW : Module.Basis (Fin r) A (Module.Dual A N), ∀ a, ∃ cf : Fin r → Ω, (∀ a', a < a' → cf a' = 0) ∧
      cf a = c a ∧ ∀ z : N, algebraMap A Ω (bW a z) = ∑ a', cf a' * Module.Dual.eval Ω L (e a' • b₀ a') z.1 := by sorry
