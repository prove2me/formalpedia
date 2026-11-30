-- Prove2me | Theorems.hex_25.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodIdempotentBadPlaces_mem_badPl
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces.mem_badPl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:06:24.356321+00:00
-- url     : https://prove2.me/theorems/25856a64-95c8-50ad-8498-8df64e2168fe
-- title:
--   Good Idempotent Bad Places: mem bad Pl
-- statement:
--   The Good Idempotent Bad Places construction uses the mem bad Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GoodIdempotentBadPlaces.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GoodIdempotentBadPlaces.lean#L79-L83

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Lev Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 LevDat P0 IsGenericPsi)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters (SSParam GoodAt typeChar centralIdem chiTame IsGeneratorFamily)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces.mem_badPl (v : HeightOneSpectrum (𝓞 D.host.F)) :
    v ∈ badPl D ↔ ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by sorry
