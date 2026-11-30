-- Prove2me | Theorems.hex_02.hex_c9.Thm_GroundTheory_PAdicHodge_EigenWitt_eq_one_of_degree_one
-- name    : GroundTheory.PAdicHodge.EigenWitt.eq_one_of_degree_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:51:26.83599+00:00
-- url     : https://prove2.me/theorems/02c9b99d-c319-579f-8df1-7c00af6cac11
-- title:
--   Eigen Witt: eq one of degree one
-- statement:
--   The Eigen Witt construction uses the eq one of degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L188-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L188-L218

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]

theorem GroundTheory.PAdicHodge.EigenWitt.eq_one_of_degree_one (ρ : Gal(PadicAlgCl p/L) →* ℂ_[p]) (hρ : Continuous ρ)
    {σ₀ : Gal(PadicAlgCl p/L)}
    (hσ₀ : unramifiedDegree L (PadicAlgCl p) σ₀ = Multiplicative.ofAdd 1) (h₀ : ρ σ₀ = 1)
    (hI : ∀ σ, unramifiedDegree L (PadicAlgCl p) σ = 1 → ρ σ = 1) (σ : Gal(PadicAlgCl p/L)) :
    ρ σ = 1 := by sorry
