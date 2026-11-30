-- Prove2me | Theorems.hex_1c.hex_f1.Thm_GlobalTheory_Cris_isChern_existsUnique_and_iso
-- name    : GlobalTheory.Cris.isChern_existsUnique_and_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:30.483518+00:00
-- url     : https://prove2.me/theorems/1cf1c6e2-29e1-4505-bd00-962d97161366
-- title:
--   Cris: is Chern exists Unique and iso
-- statement:
--   The Cris construction uses the is Chern exists Unique and iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L265-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L265-L273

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
open GlobalTheory GlobalTheory.Cris

theorem GlobalTheory.Cris.isChern_existsUnique_and_iso (R : Type) [CommRing R] (I : Ideal R) (κ : DividedPowers I)
    (X : Scheme.{0}) (s : X ⟶ Sp R) :
    (∀ L : LB X, L.IsLB → ∃! z, IsChern κ s L z) ∧
      (∀ L M : LB X, L.IsLB → M.IsLB → LBIso L M → ∀ z, IsChern κ s L z → IsChern κ s M z) := by sorry
