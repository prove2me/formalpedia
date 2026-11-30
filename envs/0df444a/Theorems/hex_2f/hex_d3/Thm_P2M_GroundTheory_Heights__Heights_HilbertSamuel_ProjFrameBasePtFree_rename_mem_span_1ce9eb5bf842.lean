-- Prove2me | Theorems.hex_2f.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_rename_mem_span_1ce9eb5bf842
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_rename_mem_span_1ce9eb5bf842
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:58.710927+00:00
-- url     : https://prove2.me/theorems/2fd3d2a5-f29a-5675-a02e-960ab734c4e0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free rename mem span 1ce9eb5bf842: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free rename mem span 1ce9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free rename mem span 1ce9eb5bf842 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free rename mem span 1ce9eb5bf842 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameBasePtFree.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameBasePtFree.lean#L26-L40

import Mathlib
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_86.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameBasePtFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameBasePtFree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_rename_mem_span_1ce9eb5bf842 {κ : Type} {D : ℕ} (e : Fin (D + 1) → Ix κ) {h : MvPolynomial (Fin (D + 1)) ℤ} {n : ℕ}
    (hh : h.IsHomogeneous n) (hn : 0 < n) :
    rename e h ∈ Ideal.span (Set.range fun k => (X (e k) : MvPolynomial (Ix κ) ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameBasePtFree».«rename_mem_span» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_rename_mem_span_1ce9eb5bf842
