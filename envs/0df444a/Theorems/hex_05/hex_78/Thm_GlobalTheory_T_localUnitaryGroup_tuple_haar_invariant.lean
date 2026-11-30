-- Prove2me | Theorems.hex_05.hex_78.Thm_GlobalTheory_T_localUnitaryGroup_tuple_haar_invariant
-- name    : GlobalTheory.T.localUnitaryGroup_tuple_haar_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:42:23.301427+00:00
-- url     : https://prove2.me/theorems/05788283-4809-5b85-b5f6-821edc67b586
-- title:
--   T: local Unitary Group tuple haar invariant
-- statement:
--   The T construction uses the local Unitary Group tuple haar invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalUnitaryGroupTupleHaarInvariantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalUnitaryGroupTupleHaarInvariantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTupleHaarInvariant
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTupleHaarInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localUnitaryGroup_tuple_haar_invariant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (a : ℕ) (μ : Measure (Fin a → Fin n → Fv F v ⊗[F] E)), μ.IsAddHaarMeasure → ∀ g : HA (Fv F v) σ J, μ.map (fun X => g • X) = μ := by sorry
