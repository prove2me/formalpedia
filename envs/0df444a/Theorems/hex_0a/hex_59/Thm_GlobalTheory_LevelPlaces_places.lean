-- Prove2me | Theorems.hex_0a.hex_59.Thm_GlobalTheory_LevelPlaces_places
-- name    : GlobalTheory.LevelPlaces.places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:55:04.159231+00:00
-- url     : https://prove2.me/theorems/0a59e6e4-2ca9-51c7-a33c-62bd94b25e5a
-- title:
--   Level Places: places
-- statement:
--   The Level Places construction uses the places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NeZeroOfIsIdemAt.lean#L46-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NeZeroOfIsIdemAt.lean#L46-L87

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeZeroOfIsIdemAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.LevelPlaces
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
variable {D : D7}

theorem GlobalTheory.LevelPlaces.places : ∀ (D : D7) (c : GlobalTheory.ChainOnto.Com D), c.Is → ∀ (f : c.Pg → GlobalTheory.FinPl.Pl D) (e : c.Pg → AE D),
    (∀ PP, Formalism.L2.NTheta.IsIdemAt (e PP) PP.1) →
    (∀ PP, ∃ ε, IsPlaceIdem D (f PP) ε ∧ e PP + cA D (e PP) = algebraMap (AF D.host.F) (AE D) ε) →
    Function.Injective f ∧ ∀ v, v ∈ c.S ↔ v ∈ Set.range f := by sorry
