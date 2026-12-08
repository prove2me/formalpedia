-- Prove2me | Theorems.hex_17.hex_77.Thm_GlobalTheory_FlatUnip_simpleSum_split
-- name    : GlobalTheory.FlatUnip.simpleSum_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:31:14.956882+00:00
-- url     : https://prove2.me/theorems/177727bf-1778-5fab-8f9c-e19d59e6cfe4
-- title:
--   Flat Unip: simple Sum split
-- statement:
--   The Flat Unip construction uses the simple Sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L78-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L78-L96

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatUnip

theorem GlobalTheory.FlatUnip.simpleSum_split {k : Type} [Field k] {ρ c : ℕ} (n : Type) [Fintype n] [DecidableEq n] (h : c = 2 * ρ)
    (u : GL (Fin c) k) (hb : ∀ l l' : Fin c, l.val < ρ → ρ ≤ l'.val → u.val l l' = 0) :
    GlobalTheory.RootEx.simpleSum (GlobalTheory.RootEx.embA n u) =
      (∑ i : Fin ρ, ∑ j : Fin ρ, if j.val = i.val + 1 then u.val (lo h i) (lo h j) else 0) +
        ∑ i : Fin ρ, ∑ j : Fin ρ, if j.val = i.val + 1 then u.val (hi h j) (hi h i) else 0 := by sorry
