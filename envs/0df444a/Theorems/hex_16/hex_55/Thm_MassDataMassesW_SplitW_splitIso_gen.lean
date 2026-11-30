-- Prove2me | Theorems.hex_16.hex_55.Thm_MassDataMassesW_SplitW_splitIso_gen
-- name    : MassDataMassesW.SplitW.splitIso_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:54:51.898889+00:00
-- url     : https://prove2.me/theorems/16557312-d277-5ba9-bdfa-3c07562091eb
-- title:
--   Split W: split Iso gen
-- statement:
--   The Split W construction uses the split Iso gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SplitG.lean#L136-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SplitG.lean#L136-L163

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

theorem MassDataMassesW.SplitW.splitIso_gen [TopologicalSpace R1] [TopologicalSpace R2] :
    ∃ e : HA (R1 × R2) σ J ≃ₜ* HA R1 σ J × HA R2 σ J,
      ⇑e = fun g => (haMap σ J (AlgHom.fst F R1 R2) g, haMap σ J (AlgHom.snd F R1 R2) g) := by sorry
