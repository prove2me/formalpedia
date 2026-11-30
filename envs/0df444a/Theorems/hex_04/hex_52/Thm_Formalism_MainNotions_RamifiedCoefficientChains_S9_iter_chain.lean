-- Prove2me | Theorems.hex_04.hex_52.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_iter_chain
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.iter_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:02.807635+00:00
-- url     : https://prove2.me/theorems/04529a64-f232-54dd-9c59-fd718971386f
-- title:
--   S9: iter chain
-- statement:
--   The S9 construction uses the iter chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L114-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L114-L133

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.iter_chain {lenO : ℕ∞} {m : ℕ} {c : ℝ} {ι : Type} (P : ι → Submodule O FF → Prop)
    (Q : ι → Prop) (hmono : ∀ i A B, B ≤ A → P i A → P i B) (A₀ : Submodule O FF) (a b : ℕ)
    (hstep : ∀ i, Q i → ∀ A, A ≤ A₀ → ∃ B, PChain lenO m c A B a b ∧ P i B) :
    ∀ L : List ι, (∀ i ∈ L, Q i) → ∀ A, A ≤ A₀ →
      ∃ B, PChain lenO m c A B (L.length * a) (L.length * b) ∧ ∀ i ∈ L, P i B := by sorry
