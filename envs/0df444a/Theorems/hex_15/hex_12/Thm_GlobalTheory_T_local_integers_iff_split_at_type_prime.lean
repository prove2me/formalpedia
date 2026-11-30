-- Prove2me | Theorems.hex_15.hex_12.Thm_GlobalTheory_T_local_integers_iff_split_at_type_prime
-- name    : GlobalTheory.T.local_integers_iff_split_at_type_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:36.569926+00:00
-- url     : https://prove2.me/theorems/15124d7a-7078-5a16-9587-f311b4756873
-- title:
--   T: local integers iff split at type prime
-- statement:
--   The T construction uses the local integers iff split at type prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalIntegersIffSplitAtTypePrimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalIntegersIffSplitAtTypePrimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIntegersIffSplitAtTypePrime
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_af.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIntegersIffSplitAtTypePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_integers_iff_split_at_type_prime : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (gp : Fin 2 → ℕ) (G : GLoc F E cm.sig gp), (∀ i, (gp i).Prime) → (∀ i, SplitsIn E (gp i)) → ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) (hv : (gp i : 𝓞 F) ∈ v.asIdeal) (x : E ⊗[F] v.adicCompletion F), x ∈ intV E v ↔ (G.sp i v hv x).1 ∈ v.adicCompletionIntegers F ∧ (G.sp i v hv x).2 ∈ v.adicCompletionIntegers F := by sorry
