-- Prove2me | Theorems.hex_2d.hex_bb.Thm_GlobalTheory_GaugeDeriv_pderiv_linForm
-- name    : GlobalTheory.GaugeDeriv.pderiv_linForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:33:51.943871+00:00
-- url     : https://prove2.me/theorems/2dbb05bb-f60f-4a17-a510-8bc80dfcbbf1
-- title:
--   Gauge Deriv: pderiv lin Form
-- statement:
--   The Gauge Deriv construction uses the pderiv lin Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/PderivLeafGaugeEqPairingAddIntegral.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/PderivLeafGaugeEqPairingAddIntegral.lean#L34-L37

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_b7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SubstEqOfCoeffEqOfKilled
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_44.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivLeafGaugeEqPairingAddIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
noncomputable section
open GlobalTheory GlobalTheory.GaugeDeriv
variable {C : Type} [Field C] {I : Fin 2 → Type} [∀ g, Fintype (I g)]
variable {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem GlobalTheory.GaugeDeriv.pderiv_linForm (e : ι → WV I → C) (e' : ι' → WV I → C) (w : WV I) (b : ι') :
    MvPowerSeries.pderiv C (Sum.inr b) (linForm e e' w) = MvPowerSeries.C (e' b w) := by sorry
