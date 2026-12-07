-- Prove2me | Theorems.hex_1c.hex_6f.Thm_GlobalTheory_PlaceProducts_mem_grpAt
-- name    : GlobalTheory.PlaceProducts.mem_grpAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:15:55.281245+00:00
-- url     : https://prove2.me/theorems/1c6f1c28-582b-5431-af7a-b3d9b146f079
-- title:
--   Place Products: mem grp At
-- statement:
--   The Place Products construction uses the mem grp At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L125-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L125-L145

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSet
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.PlaceProducts
open Classical
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem GlobalTheory.PlaceProducts.mem_grpAt {S : HSp D} {P : Pl D → Prop} {g : GA D S} :
    g ∈ grpAt S P ↔ ∀ i j, mt S g i j - (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) i j ∈ idAt D P := by sorry
