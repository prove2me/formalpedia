-- Prove2me | Theorems.hex_11.hex_38.Thm_GlobalTheory_DilChi_conjO_not_mem_sq
-- name    : GlobalTheory.DilChi.conjO_not_mem_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:15:31.289327+00:00
-- url     : https://prove2.me/theorems/1138f0ae-0dd1-52c2-a7b4-5e248a63327b
-- title:
--   Dil Chi: conj O not mem sq
-- statement:
--   The Dil Chi construction uses the conj O not mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedSplittingCharacterUnitOffPlaces.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedSplittingCharacterUnitOffPlaces.lean#L28-L36

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_39.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRamifiedPlacesHeckeCharacter
import Definitions.hex_ee.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowEqSpan
import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_06.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterConjHalfIdeleEqProdLocalStatement
import Definitions.hex_5f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSplittingCharacterUnitOffPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DilChi
open GlobalTheory.ChiUnit

theorem GlobalTheory.DilChi.conjO_not_mem_sq {E : Type} [Field E] [NumberField E] [StarRing E] {P : Pl E} {a : 𝓞 E}
    (h : a ∉ P.asIdeal ^ 2) : Formalism.L2.DIV.starO a ∉ (conjPl P).asIdeal ^ 2 := by sorry
