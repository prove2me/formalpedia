-- Prove2me | Theorems.hex_21.hex_26.Thm_GlobalTheory_FlatUnip_frame_mul
-- name    : GlobalTheory.FlatUnip.frame_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:32:01.715278+00:00
-- url     : https://prove2.me/theorems/21260297-b5e1-5188-b03b-8a6a183ab14d
-- title:
--   Flat Unip: frame mul
-- statement:
--   The Flat Unip construction uses the frame mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L33-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L33-L76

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

theorem GlobalTheory.FlatUnip.frame_mul {k : Type} [Field k] {m ρ c : ℕ} {n : Type} [Fintype n] [DecidableEq n] (h : c = 2 * ρ) (ξ s t : k)
    (hξ : ξ ≠ 0) (M : Matrix (Fin m) (Fin m) k) (E E' : Matrix (Fin m) (Fin ρ) k) (β : Matrix (Fin m) (n ⊕ Fin c) k)
    (u : Matrix (Fin c) (Fin c) k) (hu : ∀ l l', l' < l → u l l' = 0)
    (hb : ∀ l l' : Fin c, l.val < ρ → ρ ≤ l'.val → u l l' = 0)
    (h0 : ∀ r a, (M * β) r (.inl a) = β r (.inl a))
    (hlo : ∀ i r, β r (.inr (lo h i)) = s * ξ ^ (ρ - i.val) * E r i)
    (hhi : ∀ i r, β r (.inr (hi h i)) = t * (-1 / ξ) ^ (ρ - 1 - i.val) * E' r i)
    (hE : M * E = E * Matrix.of fun i j => u (lo h i) (lo h j) * ξ ^ (j.val - i.val))
    (hE' : M * E' = E' * Matrix.of fun i j => u (hi h i) (hi h j) * (-ξ) ^ (i.val - j.val)) :
    M * β = β * (fromBlocks 1 0 0 u : Matrix (n ⊕ Fin c) (n ⊕ Fin c) k) := by sorry
