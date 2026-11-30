-- Prove2me | Theorems.hex_13.hex_b2.Thm_PI_MassDataKppVolLemmas_HelpSng_piV_ne
-- name    : PI.MassDataKppVolLemmas.HelpSng_piV_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:30.274622+00:00
-- url     : https://prove2.me/theorems/13b2f1db-9bb7-4bc0-90e1-1bd8ac927716
-- title:
--   Mass Data Kpp Vol Lemmas: Help Sng pi V ne
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Help Sng pi V ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L203-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L203-L213

import Mathlib
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (p : HeightOneSpectrum (𝓞 I.F))

theorem PI.MassDataKppVolLemmas.HelpSng_piV_ne (k : HA (Fv I.F p) I.cm.sig I.J) (v : HeightOneSpectrum (𝓞 I.F)) (hv : v ≠ p) :
    piV I v (sngHA I p k) = 1 := by sorry
