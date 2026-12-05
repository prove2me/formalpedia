-- Prove2me | solution 1 for PositivityTheory.ThKF0.splitR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:39.069707+00:00
-- url     : https://prove2.me/submissions/b66e9b79-49f1-4e62-82b5-65002b520720

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_fb.hex_60.Thm_PositivityTheory_Mix_Adapt_conj_pair
import Theorems.hex_a2.hex_d7.Thm_PositivityTheory_Mix_Adapt_hTens_plane_right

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
theorem solution (hc : ∀ z, c (c z) = z) {J : Matrix α α S} (hJ : ∀ i j, c (J j i) = 1 * J i j) (J' : Matrix β β S)
    (z z' : Matrix α (β ⊕ Fin 2) S) : hTens c J (Matrix.fromBlocks J' 0 0 !![0, 1; -1, 0]) z z' =
      (fun i => z i (.inr 1)) ⬝ᵥ DR c J z' - c ((fun i => z' i (.inr 1)) ⬝ᵥ DR c J z) +
        hTens c J J' (z.submatrix id .inl) (z'.submatrix id .inl) := by
  have e : ∀ z z' : Matrix α (β ⊕ Fin 2) S, (fun i => z i (.inr 1)) ⬝ᵥ DR c J z' =
      -∑ i, ∑ k, z i (.inr 1) * J i k * c (z' k (.inr 0)) := fun z z' => by
    simp only [dotProduct, DR, mul_neg, Finset.mul_sum, mul_assoc, Finset.sum_neg_distrib]
  rw [hTens_plane_right, e, e, map_neg, conj_pair c hc hJ]
  ring
