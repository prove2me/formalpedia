-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nv_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:48.64914+00:00
-- url     : https://prove2.me/submissions/35e0eded-8bf4-46a0-9995-d3ca97b75316

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {K σ : Type} [Field K]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {τ : Type} {v : σ} (f : τ → σ) (h : ∀ x, f x ≠ v) (y : MvPolynomial τ K) : v ∉ (rename f y).vars := by
  classical
  intro hv
  obtain ⟨x, _, hx⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename f y hv)
  exact h x hx
end Formalism.MainNotions.ColumnSystems.Pf
