-- Prove2me | Theorems.hex_29.hex_89.Thm_GlobalTheory_T_twisted_sections_uniform_generators
-- name    : GlobalTheory.T.twisted_sections_uniform_generators
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:32.936092+00:00
-- url     : https://prove2.me/theorems/2989ab7a-a3cc-558e-b066-1e2758ed10f1
-- title:
--   T: twisted sections uniform generators
-- statement:
--   The T construction uses the twisted sections uniform generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedSectionsUniformGeneratorsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedSectionsUniformGeneratorsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsUniformGenerators
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_0f.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsUniformGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_sections_uniform_generators : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsNoetherian X] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {P : X.Modules}, IsCoherent P → ∀ S : ℕ → Subobject P, ClosedSys I P S → ∀ (n₁ : ℤ) (W : ∀ n : ℤ, Set Γ(GlobalTheory.twistZ P H n, ⊤)), (∀ n e, W n ⊆ twSecs H n (S e)) → (∀ n, n₁ ≤ n → ∀ e, ∀ x ∈ twSecs H n (S e), ∃ b ∈ W n, x - b ∈ twPow I H n P (e + 1)) → ∃ B : Subobject P, (B : X.Modules).IsQuasicoherent ∧ ∀ e, B ⊔ powSub I P (e + 1) = S e := by sorry
