-- Prove2me | Theorems.hex_18.hex_a9.Thm_P2M_PI_LocMassTypW_sc_mul__5f13a6e7f657
-- name    : P2M_PI_LocMassTypW_sc_mul__5f13a6e7f657
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:14:18.707864+00:00
-- url     : https://prove2.me/theorems/18a97dd1-f11b-5a84-8558-20ffed36852f
-- title:
--   P2 M PI Loc Mass Typ W sc mul  5f13a6e7f657: P2 M PI Loc Mass Typ W sc mul  5f13a6e7f657
-- statement:
--   The P2 M PI Loc Mass Typ W sc mul  5f13a6e7f657 construction uses the P2 M PI Loc Mass Typ W sc mul  5f13a6e7f657 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L34-L35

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

theorem P2M_PI_LocMassTypW_sc_mul__5f13a6e7f657 (a b : Fv F v) : sc (E := E) v a * sc (E := E) v b = sc (E := E) v (a * b) := by sorry

alias «PI».«LocMassTypW».«sc_mul'» := P2M_PI_LocMassTypW_sc_mul__5f13a6e7f657
