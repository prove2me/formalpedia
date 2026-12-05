-- Prove2me | Theorems.hex_3b.hex_97.Thm_GlobalTheory_ReadingOver_inV_of_valV_le_one
-- name    : GlobalTheory.ReadingOver.inV_of_valV_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:59:58.672358+00:00
-- url     : https://prove2.me/theorems/3b976f94-788c-5796-8f2d-d31fff4dded4
-- title:
--   Reading Over: in V of val V le one
-- statement:
--   The Reading Over construction uses the in V of val V le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRamificationOverPlaceOfCdvrReadingInCp.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRamificationOverPlaceOfCdvrReadingInCp.lean#L33-L40

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReadingOver
open GlobalTheory.GoodPts
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ_[p])
variable (T : CDVR)

theorem GlobalTheory.ReadingOver.inV_of_valV_le_one {x : T.Fr} (hx : valV T.V x ≤ 1) : InV T x := by sorry
