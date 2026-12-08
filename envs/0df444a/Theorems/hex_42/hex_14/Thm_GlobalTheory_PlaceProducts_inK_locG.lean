-- Prove2me | Theorems.hex_42.hex_14.Thm_GlobalTheory_PlaceProducts_inK_locG
-- name    : GlobalTheory.PlaceProducts.inK_locG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:15:31.598499+00:00
-- url     : https://prove2.me/theorems/4214fe59-6ed9-5133-9084-c7830bbf1fe0
-- title:
--   Place Products: in K loc G
-- statement:
--   The Place Products construction uses the in K loc G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L213-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L213-L226

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSet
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
open Classical Matrix
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem GlobalTheory.PlaceProducts.inK_locG (S : HSp D) (L : Lat S) {P : Pl D → Prop} {κ : GA D S} (hκ : InK S L P κ) {v : Pl D} (hv : P v) :
    InK S L (· = v) (locG S (pe_idem v) (cA_pe v) κ) := by sorry
