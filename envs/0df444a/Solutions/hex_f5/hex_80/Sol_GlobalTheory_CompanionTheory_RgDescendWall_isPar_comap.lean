-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.isPar_comap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:34:15.580734+00:00
-- url     : https://prove2.me/submissions/1e846df6-3a56-43d5-a021-f2942de7f6a9

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
variable {Γ K P : Subgroup G} {Γ₁ K₁ : Subgroup G₁} {j : G₁ →* G} {c : G → ℂ}
theorem solution (hj : Continuous j) (hΓ : Γ₁.map j = Γ) (hi : Iwa (P.comap j) K₁)
    (h : IsPar Γ K P c) : IsPar Γ₁ K₁ (P.comap j) (c ∘ j) := by
  refine ⟨h.closed.preimage hj, hi, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p hp q hq
    simp only [Function.comp, map_mul]
    exact h.ch.mul _ hp _ hq
  · intro p hp
    exact h.ch.norm _ hp
  · intro γ hγ hγP
    exact h.ch.rat _ (hΓ ▸ Subgroup.mem_map_of_mem j hγ) hγP
  · exact h.ch.cont.comp hj.continuousOn (fun _ hx => hx)
