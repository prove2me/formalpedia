-- Prove2me | Theorems.hex_13.hex_0c.Thm_GlobalTheory_T_local_integers_quotient_surjection
-- name    : GlobalTheory.T.local_integers_quotient_surjection
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:01:52.198076+00:00
-- url     : https://prove2.me/theorems/130c0a75-6e53-5c34-96e6-eefd7741e43f
-- title:
--   T: local integers quotient surjection
-- statement:
--   The T construction uses the local integers quotient surjection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjectionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjectionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjection
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_51.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_integers_quotient_surjection : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ ρ : intLoc (maximalRealSubfield E) E v →+* 𝓞 E ⧸ extIdeal v, Function.Surjective ρ ∧ (∀ x, ρ (intLocIncl v x) = Ideal.Quotient.mk (extIdeal v) x) ∧ ∀ z, ρ z = 0 ↔ z ∈ (extIdeal v).map (intLocIncl v) := by sorry
