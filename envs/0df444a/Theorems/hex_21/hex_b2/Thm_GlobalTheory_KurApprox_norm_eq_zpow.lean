-- Prove2me | Theorems.hex_21.hex_b2.Thm_GlobalTheory_KurApprox_norm_eq_zpow
-- name    : GlobalTheory.KurApprox.norm_eq_zpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:34:18.300886+00:00
-- url     : https://prove2.me/theorems/21b29f52-6cd3-5c12-a445-c07987e42f89
-- title:
--   Kur Approx: norm eq zpow
-- statement:
--   The Kur Approx construction uses the norm eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteUnramifiedApproximationPadic.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteUnramifiedApproximationPadic.lean#L36-L55

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_c0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormEqOfMemClosure
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
import Definitions.hex_ad.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteUnramifiedApproximationPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KurApprox
open Polynomial
variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] [NumberField K] (ψ : K →+* ℂ_[p])

theorem GlobalTheory.KurApprox.norm_eq_zpow {π : K} (hπ0 : π ≠ 0) (hπ : vLa (placeAt ψ) π = 1) {x : K} (hx : x ≠ 0) :
    ‖ψ x‖ = ‖ψ π‖ ^ vLa (placeAt ψ) x := by sorry
