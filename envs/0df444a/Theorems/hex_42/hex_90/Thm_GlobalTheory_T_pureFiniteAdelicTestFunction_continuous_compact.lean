-- Prove2me | Theorems.hex_42.hex_90.Thm_GlobalTheory_T_pureFiniteAdelicTestFunction_continuous_compact
-- name    : GlobalTheory.T.pureFiniteAdelicTestFunction_continuous_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:08:24.363834+00:00
-- url     : https://prove2.me/theorems/4290f459-4bc2-5b30-bb50-489c2f71783a
-- title:
--   T: pure Finite Adelic Test Function continuous compact
-- statement:
--   The T construction uses the pure Finite Adelic Test Function continuous compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PureFiniteAdelicTestFunctionContinuousCompactStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PureFiniteAdelicTestFunctionContinuousCompactStatement.lean#L8-L9

import Mathlib
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompact
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_87.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pureFiniteAdelicTestFunction_continuous_compact : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d M n : ℕ) (b : Module.Basis (Fin d) F E) (Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ) (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ), IsPureFin b Φf Φv → Continuous Φf ∧ HasCompactSupport Φf := by sorry
