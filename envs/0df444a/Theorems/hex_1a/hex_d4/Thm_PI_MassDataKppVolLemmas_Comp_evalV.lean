-- Prove2me | Theorems.hex_1a.hex_d4.Thm_PI_MassDataKppVolLemmas_Comp_evalV
-- name    : PI.MassDataKppVolLemmas.Comp_evalV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:11:13.16758+00:00
-- url     : https://prove2.me/theorems/1ad4a824-3726-541a-8dc8-29ae4568a401
-- title:
--   Mass Data Kpp Vol Lemmas: Comp eval V
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Comp eval V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L20-L20

import Mathlib
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)

theorem PI.MassDataKppVolLemmas.Comp_evalV (v : HeightOneSpectrum (𝓞 I.F)) (a : Af I.F) : evalV I.F v a = a v := by sorry
