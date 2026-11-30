-- Prove2me | Theorems.hex_3f.hex_83.Thm_MassDataMassesW_SplitW_continuous_mix
-- name    : MassDataMassesW.SplitW.continuous_mix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:24.864753+00:00
-- url     : https://prove2.me/theorems/3f831d9f-522f-506d-b516-cbc4ed2c5cc6
-- title:
--   Split W: continuous mix
-- statement:
--   The Split W construction uses the continuous mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SplitG.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SplitG.lean#L123-L127

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]

theorem MassDataMassesW.SplitW.continuous_mix {X : Type} [TopologicalSpace X] [TopologicalSpace R1] [TopologicalSpace R2]
    {A : X → Matrix (Fin n) (Fin n) (R1 ⊗[F] E)} {B : X → Matrix (Fin n) (Fin n) (R2 ⊗[F] E)}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun x => mix R1 R2 (A x) (B x) := by sorry
