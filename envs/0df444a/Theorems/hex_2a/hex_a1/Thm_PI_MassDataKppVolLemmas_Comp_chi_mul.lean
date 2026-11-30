-- Prove2me | Theorems.hex_2a.hex_a1.Thm_PI_MassDataKppVolLemmas_Comp_chi_mul
-- name    : PI.MassDataKppVolLemmas.Comp_chi_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:11:13.167825+00:00
-- url     : https://prove2.me/theorems/2aa17e38-913b-549d-b25f-cf14d8d1aac1
-- title:
--   Mass Data Kpp Vol Lemmas: Comp chi mul
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Comp chi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L100-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L100-L115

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
variable (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)

theorem PI.MassDataKppVolLemmas.Comp_chi_mul (p : HeightOneSpectrum (𝓞 I.F)) (t : Af I.F ⊗[I.F] I.E) :
    (chi I p ⊗ₜ[I.F] (1 : I.E)) * t = thetaP I p (tensMap (E := I.E) (evalV I.F p) t) := by sorry
