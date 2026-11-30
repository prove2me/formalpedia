-- Prove2me | Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
-- name    : P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:12:47.492274+00:00
-- url     : https://prove2.me/theorems/216fbec1-74dc-5272-aec1-7a5eca828e04
-- title:
--   P2 M Global Theory Split Read Irr to Irr Rep   68d42d7a13c4: P2 M Global Theory Split Read Irr to Irr Rep   68d42d7a13c4
-- statement:
--   The P2 M Global Theory Split Read Irr to Irr Rep   68d42d7a13c4 construction uses the P2 M Global Theory Split Read Irr to Irr Rep   68d42d7a13c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L55-L55

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitRead
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh GlobalTheory.RowTie GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [instance] Irr.acg Irr.mod
variable {k}

theorem P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4 {n : ℕ} (π : Irr k n) : π.toIrrRep.ρ = π.π := by sorry

alias «GlobalTheory».«SplitRead».«Irr».«toIrrRep_ρ» := P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4

attribute [defeq] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
