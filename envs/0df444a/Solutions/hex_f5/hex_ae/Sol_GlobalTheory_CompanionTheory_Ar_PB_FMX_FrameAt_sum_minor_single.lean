-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.sum_minor_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:38.88833+00:00
-- url     : https://prove2.me/submissions/4c6409e7-c8f7-4a75-b7a5-f519d328dfcb

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_50.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_minorIJ_single
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} (c : Finset (Fin N) → R) (M : Matrix (Fin N) (Fin N) R)
    (a₀ : Fin N) : ∑ I, c I * minorIJ M I {a₀} = ∑ a, c {a} * M a a₀ := by
  classical
  have himg : ∑ a, c {a} * M a a₀ =
      ∑ I ∈ Finset.univ.image (fun a : Fin N => ({a} : Finset (Fin N))), c I * minorIJ M I {a₀} := by
    rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    exact Finset.sum_congr rfl fun a _ => by rw [minorIJ_single]
  rw [himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun I _ hI => ?_
  have hc : I.card ≠ ({a₀} : Finset (Fin N)).card := fun e => by
    rw [Finset.card_singleton] at e
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 e
    exact hI (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  rw [minorIJ, dif_neg hc, mul_zero]
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
