-- Prove2me | Theorems.hex_48.hex_9d.Thm_Formalism_MainNotions_LiftingTheory_hstra_abs
-- name    : Formalism.MainNotions.LiftingTheory.hstra_abs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:16:05.813578+00:00
-- url     : https://prove2.me/theorems/489df078-f273-5ba3-9bba-5815bfd32664
-- title:
--   Lifting Theory: hstra abs
-- statement:
--   The Lifting Theory construction uses the hstra abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3595-L3665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3595-L3665

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.LiftingTheory.hstra_abs {A' R D ι₁ ι₂ : Type} [CommRing A'] [CommRing R] [AddCommGroup D] [Module A' D]
    (N' : Submodule A' D) [Fintype ι₁] (Θ : (ι₂ → R) →+* A') (hΘ : Function.Bijective Θ)
    (I : Ideal A') (I₀ : Ideal R) [IsAdicComplete I₀ R]
    (hI : ∀ (k : ℕ) (a : A'), a ∈ I ^ k ↔ ∃ f : ι₂ → R, (∀ i, f i ∈ I₀ ^ k) ∧ Θ f = a)
    (b : ι₁ → D) (hb : ∀ j, b j ∈ N') (huniq : ∀ a : ι₁ → A', ∑ j, a j • b j = 0 → a = 0)
    (hspan : ∀ x ∈ N', ∃ a : ι₁ → A', x = ∑ j, a j • b j) : IsAdicComplete I ↥N' := by sorry
