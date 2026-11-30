-- Prove2me | Theorems.hex_26.hex_50.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_box_of_fibres
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.box_of_fibres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:34.326557+00:00
-- url     : https://prove2.me/theorems/2650e71e-78ca-5c49-8d46-2da63137a8e8
-- title:
--   Symmetric Form Blocks: box of fibres
-- statement:
--   The Symmetric Form Blocks construction uses the box of fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BoxOfFibres.lean#L89-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BoxOfFibres.lean#L89-L106

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_ce.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {s t : ℕ} (u : Fin t → Fin s)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.box_of_fibres (hu : Function.Injective u) (W : Fin s → Finset ℕ) (F : (Fin s → ℕ) → ℝ)
    (G : Fin t → (Fin s → ℕ) → ℝ) (ε : ℝ) (hne : (Fintype.piFinset W).Nonempty)
    (h : ∀ a ∈ Fintype.piFinset W, ∑ n ∈ Fintype.piFinset (fun i => W (u i)), F (ovr u a n) ≤
      ε * ∑ i, ∑ n ∈ Fintype.piFinset (fun i => W (u i)), G i (ovr u a n)) :
    ∑ a ∈ Fintype.piFinset W, F a ≤ ε * ∑ i, ∑ a ∈ Fintype.piFinset W, G i a := by sorry
