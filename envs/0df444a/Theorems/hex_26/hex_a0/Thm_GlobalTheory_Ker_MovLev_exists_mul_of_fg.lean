-- Prove2me | Theorems.hex_26.hex_a0.Thm_GlobalTheory_Ker_MovLev_exists_mul_of_fg
-- name    : GlobalTheory.Ker.MovLev.exists_mul_of_fg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:17:01.880079+00:00
-- url     : https://prove2.me/theorems/26a0ccc3-85ec-595d-9178-7395e5a13815
-- title:
--   Mov Lev: exists mul of fg
-- statement:
--   The Mov Lev construction uses the exists mul of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L21-L30

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_56.hex_8b.Thm_GlobalTheory_SW_Lev_exists_mul_of_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (Af singleV)
open scoped TensorProduct Matrix Classical

theorem GlobalTheory.Ker.MovLev.exists_mul_of_fg {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (P : Submonoid O)
    {L L' : Submodule O M} (hL : L.FG) (h : ∀ v ∈ L, ∃ s ∈ P, s • v ∈ L') :
    ∃ s ∈ P, ∀ v ∈ L, s • v ∈ L' := by sorry
