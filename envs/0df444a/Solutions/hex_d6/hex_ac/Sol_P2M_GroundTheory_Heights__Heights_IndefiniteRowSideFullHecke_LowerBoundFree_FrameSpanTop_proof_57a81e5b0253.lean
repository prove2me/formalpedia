-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_FrameSpanTop_proof_57a81e5b0253
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:20.452135+00:00
-- url     : https://prove2.me/submissions/e4073f81-cd49-4e8d-ada2-dcb1df2ece66

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_5c.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFrameSpanTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
namespace FrameSpanTop
theorem _root_.solution : FrameSpanTop.Statement := by
  intro K _ ι _ Ω _ E _ _ N y W c f b hb
  obtain ⟨h0, -, -, hli, -⟩ := hb
  obtain ⟨k, f', c', -, -, hsum, hfr⟩ := W.frame c h0
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hsum
    · exact hk
  obtain ⟨b0, hli0, hsp0, -⟩ := hfr ⟨0, hk⟩
  let B : Module.Basis (Fin N) Ω E := Module.Basis.mk hli0 hsp0.ge
  have : FiniteDimensional Ω E := Module.Basis.finiteDimensional_of_finite B
  have hrank : Module.finrank Ω E = N := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
end FrameSpanTop
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
