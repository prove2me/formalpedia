-- Prove2me | Theorems.hex_3e.hex_85.Thm_GlobalTheory_LevSplit_ksph_iff
-- name    : GlobalTheory.LevSplit.ksph_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:55:48.459232+00:00
-- url     : https://prove2.me/theorems/3e85c379-4674-531a-80b8-b553a0ada079
-- title:
--   Lev Split: ksph iff
-- statement:
--   The Lev Split construction uses the ksph iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelHyperspecialTrivialCharacterSplitsOffPlaces.lean#L470-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelHyperspecialTrivialCharacterSplitsOffPlaces.lean#L470-L482

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {D : D7}

theorem GlobalTheory.LevSplit.ksph_iff (V : HSp D) (g : GA D V) : g ∈ KsphC V ∅ ↔ g ∈ GfC V ∧
    (∀ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V),
      (finE V g).1 *ᵥ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V)) ∧
    ∀ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V),
      ((finE V g)⁻¹).1 *ᵥ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (L0sub V) := by sorry
