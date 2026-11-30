-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:42:19.665075+00:00
-- url     : https://prove2.me/submissions/f54cbcaa-3d39-4092-b7d9-9837110965de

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
theorem _root_.solution {v : σ} {F G : MvPolynomial σ K} (h1 : v ∉ F.vars) (h2 : v ∉ G.vars) : v ∉ (F + G).vars := by
  classical
  intro h
  rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset F G h) with h' | h'
  · exact h1 h'
  · exact h2 h'
end Formalism.MainNotions.ColumnSystems.Pf
