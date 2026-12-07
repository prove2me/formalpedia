-- Prove2me | Theorems.hex_3e.hex_30.Thm_GlobalTheory_CompanionTheory_GE_TwGen_exists_alg_of_twSecs
-- name    : GlobalTheory.CompanionTheory.GE.TwGen.exists_alg_of_twSecs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:17:10.113325+00:00
-- url     : https://prove2.me/theorems/3e309746-cad7-5450-88fa-c9471316519f
-- title:
--   Tw Gen: exists alg of tw Secs
-- statement:
--   The Tw Gen construction uses the exists alg of tw Secs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedSectionsUniformGenerators.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedSectionsUniformGenerators.lean#L18-L40

import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_43.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafQuasicoherentStatement
import Definitions.hex_b7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeOfTwistedSectionMemStatement
import Definitions.hex_94.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafAddLeSupStatement
import Definitions.hex_9f.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeIdealPowerStatement
import Definitions.hex_31.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentNoetherianMaximalSubsheafStatement
import Definitions.hex_d7.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistSectionsGenerateSubsheafStatement
import Definitions.hex_4e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsUniformGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen

theorem GlobalTheory.CompanionTheory.GE.TwGen.exists_alg_of_twSecs : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsNoetherian X] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {P : X.Modules}, IsCoherent P → ∀ S : ℕ → Subobject P, ClosedSys I P S → ∀ (n₁ : ℤ) (W : ∀ n : ℤ, Set Γ(GlobalTheory.twistZ P H n, ⊤)), (∀ n e, W n ⊆ twSecs H n (S e)) → (∀ n, n₁ ≤ n → ∀ e, ∀ x ∈ twSecs H n (S e), ∃ b ∈ W n, x - b ∈ twPow I H n P (e + 1)) → ∃ B : Subobject P, (B : X.Modules).IsQuasicoherent ∧ ∀ e, B ⊔ powSub I P (e + 1) = S e := by sorry
