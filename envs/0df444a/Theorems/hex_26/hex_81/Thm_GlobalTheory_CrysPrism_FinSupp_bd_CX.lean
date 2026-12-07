-- Prove2me | Theorems.hex_26.hex_81.Thm_GlobalTheory_CrysPrism_FinSupp_bd_CX
-- name    : GlobalTheory.CrysPrism.FinSupp.bd_CX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:50.691165+00:00
-- url     : https://prove2.me/theorems/26815584-2843-5c73-b7f5-54aa5498bbfd
-- title:
--   Fin Supp: bd CX
-- statement:
--   The Fin Supp construction uses the bd CX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L36-L41

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_f3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowMemFiniteSupportDoublePowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.FinSupp
variable {K : Type} [CommRing K]

theorem GlobalTheory.CrysPrism.FinSupp.bd_CX : Bd 1 (C X : K⟦X⟧⟦X⟧) := by sorry
