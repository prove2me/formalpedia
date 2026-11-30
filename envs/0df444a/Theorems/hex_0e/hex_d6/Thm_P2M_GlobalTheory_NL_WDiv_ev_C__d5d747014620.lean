-- Prove2me | Theorems.hex_0e.hex_d6.Thm_P2M_GlobalTheory_NL_WDiv_ev_C__d5d747014620
-- name    : P2M_GlobalTheory_NL_WDiv_ev_C__d5d747014620
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:59:29.851452+00:00
-- url     : https://prove2.me/theorems/0ed64320-94fb-4474-861d-8c9107b840f8
-- title:
--   P2 M Global Theory NL WDiv ev C  d5d747014620: P2 M Global Theory NL WDiv ev C  d5d747014620
-- statement:
--   The P2 M Global Theory NL WDiv ev C  d5d747014620 construction uses the P2 M Global Theory NL WDiv ev C  d5d747014620 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L13-L17

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
variable {O : Type} [CommRing O] {L : Type} [Field L] [Algebra O L]

theorem P2M_GlobalTheory_NL_WDiv_ev_C__d5d747014620 (ev : PowerSeries O →ₐ[O] PowerSeries L) (c : O) :
    ev (PowerSeries.C c) = PowerSeries.C (algebraMap O L c) := by sorry

alias «GlobalTheory».«NL».«WDiv».«ev_C'» := P2M_GlobalTheory_NL_WDiv_ev_C__d5d747014620
