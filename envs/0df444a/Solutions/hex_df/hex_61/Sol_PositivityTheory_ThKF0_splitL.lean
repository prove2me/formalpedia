-- Prove2me | solution 1 for PositivityTheory.ThKF0.splitL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:30:19.403806+00:00
-- url     : https://prove2.me/submissions/56408a05-6d83-4df2-a059-3c0b0d9af286

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_fb.hex_60.Thm_PositivityTheory_Mix_Adapt_conj_pair
import Theorems.hex_59.hex_8f.Thm_PositivityTheory_Mix_Adapt_hTens_plane_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]
theorem solution (hc : ∀ z, c (c z) = z) (J : Matrix α α S) {J' : Matrix β β S} (hJ : ∀ i j, c (J' j i) = -1 * J' i j)
    (z z' : Matrix (α ⊕ Fin 2) β S) : hTens c (Matrix.fromBlocks J 0 0 !![0, 1; 1, 0]) J' z z' =
      z (.inr 1) ⬝ᵥ DL c J' z' - c (z' (.inr 1) ⬝ᵥ DL c J' z) + hTens c J J' (z.submatrix .inl id) (z'.submatrix .inl id) := by
  have e : ∀ z z' : Matrix (α ⊕ Fin 2) β S, z (.inr 1) ⬝ᵥ DL c J' z' =
      ∑ i, ∑ k, z (.inr 1) i * J' i k * c (z' (.inr 0) k) := fun z z' => by
    simp only [dotProduct, DL, Finset.mul_sum, mul_assoc]
  rw [hTens_plane_left, e, e, conj_pair c hc hJ]
  ring
