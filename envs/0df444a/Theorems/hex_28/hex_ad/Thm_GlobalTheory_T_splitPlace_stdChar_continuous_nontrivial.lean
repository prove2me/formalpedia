-- Prove2me | Theorems.hex_28.hex_ad.Thm_GlobalTheory_T_splitPlace_stdChar_continuous_nontrivial
-- name    : GlobalTheory.T.splitPlace_stdChar_continuous_nontrivial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:04:37.335485+00:00
-- url     : https://prove2.me/theorems/28ad053b-6aa5-54db-8965-2151cb9000f7
-- title:
--   T: split Place std Char continuous nontrivial
-- statement:
--   The T construction uses the split Place std Char continuous nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceStdCharContinuousNontrivialStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceStdCharContinuousNontrivialStatement.lean#L12-L13

import Mathlib
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceStdCharContinuousNontrivial
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_ae.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceStdCharContinuousNontrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.splitPlace_stdChar_continuous_nontrivial : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k) (ψ : AddChar (AF D.host.F) ℂ) (χ : AddChar k Circle), p.IsChar ψ χ → IsStdChar D ψ (-1) → Continuous χ ∧ χ ≠ 1 := by sorry
