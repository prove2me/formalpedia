-- Prove2me | Theorems.hex_04.hex_c2.Thm_GlobalTheory_FrobInt_dvd_of_sharpRoot_dvd
-- name    : GlobalTheory.FrobInt.dvd_of_sharpRoot_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:27:49.370794+00:00
-- url     : https://prove2.me/theorems/04c2a680-ab24-5644-beea-d251d6f04bbc
-- title:
--   Frob Int: dvd of sharp Root dvd
-- statement:
--   The Frob Int construction uses the dvd of sharp Root dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L33-L47

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
open Ideal
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.FrobInt.dvd_of_sharpRoot_dvd [IsDomain O] (a b : PreTilt O p) (ha : ∀ n, sharpRoot a n ≠ 0)
    (h : ∀ n, sharpRoot a n ∣ sharpRoot b n) : a ∣ b := by sorry
