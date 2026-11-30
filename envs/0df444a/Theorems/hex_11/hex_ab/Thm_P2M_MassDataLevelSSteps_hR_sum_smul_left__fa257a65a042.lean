-- Prove2me | Theorems.hex_11.hex_ab.Thm_P2M_MassDataLevelSSteps_hR_sum_smul_left__fa257a65a042
-- name    : P2M_MassDataLevelSSteps_hR_sum_smul_left__fa257a65a042
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:46.412487+00:00
-- url     : https://prove2.me/theorems/11ab1899-64f8-5256-9890-ca31a711bfe3
-- title:
--   P2 M Mass Data Level SSteps h R sum smul left  fa257a65a042: P2 M Mass Data Level SSteps h R sum smul left  fa257a65a042
-- statement:
--   The P2 M Mass Data Level SSteps h R sum smul left  fa257a65a042 construction uses the P2 M Mass Data Level SSteps h R sum smul left  fa257a65a042 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviComp.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LeviComp.lean#L34-L38

import Mathlib
import Definitions.hex_ff.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviRat
import Definitions.hex_ca.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem P2M_MassDataLevelSSteps_hR_sum_smul_left__fa257a65a042 {ι : Type} (s : Finset ι) (d : ι → R ⊗[F] E) (v : ι → Fin n → R ⊗[F] E)
    (y : Fin n → R ⊗[F] E) : hR R σ J (∑ i ∈ s, d i • v i) y = ∑ i ∈ s, sigR R σ (d i) * hR R σ J (v i) y := by sorry

alias «MassDataLevelSSteps».«hR_sum_smul_left'» := P2M_MassDataLevelSSteps_hR_sum_smul_left__fa257a65a042
