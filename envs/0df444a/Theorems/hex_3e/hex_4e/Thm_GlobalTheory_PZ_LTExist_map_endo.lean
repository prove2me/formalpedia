-- Prove2me | Theorems.hex_3e.hex_4e.Thm_GlobalTheory_PZ_LTExist_map_endo
-- name    : GlobalTheory.PZ.LTExist.map_endo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:06:43.072894+00:00
-- url     : https://prove2.me/theorems/3e4ea287-e51f-549c-b25b-114d5fadd7de
-- title:
--   LTExist: map endo
-- statement:
--   The LTExist construction uses the map endo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L141-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L141-L163

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist

theorem GlobalTheory.PZ.LTExist.map_endo {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) {q : ℕ} (hq : q ≠ 0) {c a : R}
    {φ : PowerSeries R} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = a)
    (h2 : PowerSeries.C c * φ + φ ^ q =
      PowerSeries.subst (PowerSeries.C c * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ) :
    PowerSeries.constantCoeff (PowerSeries.map ρ φ) = 0 ∧
      PowerSeries.coeff 1 (PowerSeries.map ρ φ) = ρ a ∧
      PowerSeries.C (ρ c) * PowerSeries.map ρ φ + PowerSeries.map ρ φ ^ q =
        PowerSeries.subst (PowerSeries.C (ρ c) * PowerSeries.X + PowerSeries.X ^ q : PowerSeries S)
          (PowerSeries.map ρ φ) := by sorry
