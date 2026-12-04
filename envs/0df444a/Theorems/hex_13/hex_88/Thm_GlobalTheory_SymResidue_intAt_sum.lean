-- Prove2me | Theorems.hex_13.hex_88.Thm_GlobalTheory_SymResidue_intAt_sum
-- name    : GlobalTheory.SymResidue.intAt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:37.473939+00:00
-- url     : https://prove2.me/theorems/1388ecf4-2339-577d-8e9e-af92c887df5d
-- title:
--   Sym Residue: int At sum
-- statement:
--   The Sym Residue construction uses the int At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelCharacterByResidueCharacter.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelCharacterByResidueCharacter.lean#L24-L29

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_3d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelCharacterByResidueCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymResidue

theorem GlobalTheory.SymResidue.intAt_sum {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (f : ℕ → E)
    (h : ∀ i < n, IntAt P (f i)) : IntAt P (∑ i ∈ Finset.range n, f i) := by sorry
