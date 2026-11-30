-- Prove2me | Theorems.hex_45.hex_12.Thm_P2M_PI_LocMassTypW_sc_one__1bd060fac39b
-- name    : P2M_PI_LocMassTypW_sc_one__1bd060fac39b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:20:34.768942+00:00
-- url     : https://prove2.me/theorems/45128c30-095a-5913-8f1e-0a6e933f2e8c
-- title:
--   P2 M PI Loc Mass Typ W sc one  1bd060fac39b: P2 M PI Loc Mass Typ W sc one  1bd060fac39b
-- statement:
--   The P2 M PI Loc Mass Typ W sc one  1bd060fac39b construction uses the P2 M PI Loc Mass Typ W sc one  1bd060fac39b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L37-L37

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMulMem
import Definitions.hex_94.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}

theorem P2M_PI_LocMassTypW_sc_one__1bd060fac39b : sc (E := E) v (1 : Fv F v) = 1 := by sorry

alias «PI».«LocMassTypW».«sc_one'» := P2M_PI_LocMassTypW_sc_one__1bd060fac39b
