-- Prove2me | Theorems.hex_2b.hex_e8.Thm_GlobalTheory_FlatCM_dvd_of_smul_end_eq_smul
-- name    : GlobalTheory.FlatCM.dvd_of_smul_end_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:25:35.712684+00:00
-- url     : https://prove2.me/theorems/2be873e7-bf2e-58bb-820d-04660be42b41
-- title:
--   Flat CM: dvd of smul end eq smul
-- statement:
--   The Flat CM construction uses the dvd of smul end eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulOfRankOne.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulOfRankOne.lean#L14-L46

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM Polynomial

theorem GlobalTheory.FlatCM.dvd_of_smul_end_eq_smul {R M : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] (f : Module.End R M) {a b : R} (ha : a ≠ 0)
    (h : ∀ x, a • f x = b • x) {x₀ : M} (hx₀ : x₀ ≠ 0) : a ∣ b := by sorry
