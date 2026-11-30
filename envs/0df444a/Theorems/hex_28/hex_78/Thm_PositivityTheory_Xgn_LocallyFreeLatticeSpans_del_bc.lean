-- Prove2me | Theorems.hex_28.hex_78.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_del_bc
-- name    : PositivityTheory.Xgn.LocallyFreeLatticeSpans.del_bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:57:49.90648+00:00
-- url     : https://prove2.me/theorems/287898b3-4860-523a-9913-2f46cb1db4b3
-- title:
--   Locally Free Lattice Spans: del bc
-- statement:
--   The Locally Free Lattice Spans construction uses the del bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L322-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L322-L344

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [Fintype F] {n : ℕ}
  {Sg : Type} {r s : Sg → ℕ} {D : LieLatticeData Ω F n Sg r s} {R : Subalgebra o Ω} {p : ℕ} {w : Ω}
  {C : Type} [Field C] [Algebra o C] [Algebra Ω C] {RC : Subalgebra o C}

theorem PositivityTheory.Xgn.LocallyFreeLatticeSpans.del_bc (hD : D.Base R p w) (hw0 : w ≠ 0) (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC) (τ : Sg) :
    (∀ b, (∃ c, (b, c) ∈ (D.bc RC).Del τ) ↔ algebraMap Ω C w • b ∈ stdLat RC _) ∧
    (∀ c, (∃ b, (b, c) ∈ (D.bc RC).Del τ) ↔ algebraMap Ω C w • c ∈ (D.bc RC).omHT τ) ∧
    (∀ c, (0, c) ∈ (D.bc RC).Del τ ↔ c ∈ (D.bc RC).omHT τ) ∧
    ∀ b, (b, 0) ∈ (D.bc RC).Del τ ↔ ∃ a, (a, b) ∈ (D.bc RC).Gam τ := by sorry
