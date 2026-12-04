-- Prove2me | Theorems.hex_23.hex_aa.Thm_GlobalTheory_ChiGrid_Places_stairId_st
-- name    : GlobalTheory.ChiGrid.Places.stairId_st
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:26.106706+00:00
-- url     : https://prove2.me/theorems/23aa9714-ef71-5d6a-be6e-73dd8d37e9a7
-- title:
--   Places: stair Id st
-- statement:
--   The Places construction uses the stair Id st property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BasePlaceNotMemChiGridBadPlaces.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BasePlaceNotMemChiGridBadPlaces.lean#L108-L113

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Formalism.L2.Host Formalism.L2.DIV
variable {T : Type}
open GlobalTheory.ChiGrid.Places
variable {L : LevCh D T} (P : Places L)

theorem GlobalTheory.ChiGrid.Places.stairId_st (sc : Consts) (c : ℕ) (p : Fin c) : stairId (P.stA sc) (P.stAbar sc) c p =
    stairId D.host.AA D.host.AAbar c p *
      ((P.modul sc : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ^ (p.1 + 1) *
      (((P.modulBar sc : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ^ (c - p.1))⁻¹ := by sorry
