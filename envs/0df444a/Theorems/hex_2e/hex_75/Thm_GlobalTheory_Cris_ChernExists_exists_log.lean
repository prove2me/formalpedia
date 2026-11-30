-- Prove2me | Theorems.hex_2e.hex_75.Thm_GlobalTheory_Cris_ChernExists_exists_log
-- name    : GlobalTheory.Cris.ChernExists.exists_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:43:07.605995+00:00
-- url     : https://prove2.me/theorems/2e751aec-622e-5580-bdf3-b2e4fa222be6
-- title:
--   Chern Exists: exists log
-- statement:
--   The Chern Exists construction uses the exists log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L40-L44

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}

theorem GlobalTheory.Cris.ChernExists.exists_log (T : Thick γ s) {a b : T.B} (hb : IsUnit (T.π b)) (h : T.π a = T.π b) :
    ∃ f ∈ T.J, dpExp T.δ f * b = a := by sorry
