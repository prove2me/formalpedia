-- Prove2me | Theorems.hex_27.hex_a2.Thm_GlobalTheory_LocalUnitaryHaar_haar_tuple_invariant
-- name    : GlobalTheory.LocalUnitaryHaar.haar_tuple_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:33:50.575056+00:00
-- url     : https://prove2.me/theorems/27a26a57-93d3-5693-b615-df5ad688f332
-- title:
--   Local Unitary Haar: haar tuple invariant
-- statement:
--   The Local Unitary Haar construction uses the haar tuple invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalUnitaryGroupTupleHaarInvariant.lean#L137-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalUnitaryGroupTupleHaarInvariant.lean#L137-L158

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTupleHaarInvariant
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
noncomputable section
open GlobalTheory GlobalTheory.LocalUnitaryHaar
open PI.VolSemiDirect.W.Cj Measure
open scoped NNReal Matrix

theorem GlobalTheory.LocalUnitaryHaar.haar_tuple_invariant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (a : ℕ) (μ : Measure (Fin a → Fin n → Fv F v ⊗[F] E)), μ.IsAddHaarMeasure → ∀ g : HA (Fv F v) σ J, μ.map (fun X => g • X) = μ := by sorry
