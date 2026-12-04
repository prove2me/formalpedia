-- Prove2me | Theorems.hex_1b.hex_3e.Thm_GlobalTheory_SymTieExists_hom_extend
-- name    : GlobalTheory.SymTieExists.hom_extend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:15:30.424248+00:00
-- url     : https://prove2.me/theorems/1b3edc6a-dc17-557b-bb13-f171379f3513
-- title:
--   Sym Tie Exists: hom extend
-- statement:
--   The Sym Tie Exists construction uses the hom extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAddChar.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAddChar.lean#L13-L21

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymTieExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge

theorem GlobalTheory.SymTieExists.hom_extend {A B C : Type} [AddCommGroup A] [AddCommGroup B] [CommGroup C]
    (hC : ∀ n : ℕ, n ≠ 0 → ∀ c : C, ∃ d : C, d ^ n = c) (i : A →+ B) (hi : Function.Injective i)
    (f : A →+ Additive C) : ∃ g : B →+ Additive C, ∀ a, g (i a) = f a := by sorry
