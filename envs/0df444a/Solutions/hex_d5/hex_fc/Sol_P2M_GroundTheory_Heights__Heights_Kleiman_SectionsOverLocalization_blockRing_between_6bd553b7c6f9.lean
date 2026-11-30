-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_blockRing_between_6bd553b7c6f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:41:10.423486+00:00
-- url     : https://prove2.me/submissions/e7280589-151d-4eda-ab97-712d47ce8db7

import Mathlib
import Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_43.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdNotMemPrimeOfForall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (y : (Σ k, ι k) → Ω) (k₀ : K) (j : ι k₀) (c : ∀ k, ι k) (hcj : c k₀ = j)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (w : ∀ k, ι k → Ω)
    (hw : ∀ k a b, y ⟨k, a⟩ * w k b ∈
      chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => j))
    (b : ∀ k, ι k) :
    chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => j) ≤ chartRingOver S y c ∧
      chartRingOver S y c ≤ powMulMem _ (∏ k, y ⟨k, c k⟩ * w k (b k)) (prod_mem fun k _ => hw k (c k) (b k)) := by
  subst hcj
  refine ⟨?_, ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨⟨⟩, i⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨⟨k₀, i⟩, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨k, a⟩, rfl⟩
    refine ⟨1, ?_⟩
    have hk := hc k
    have h : (∏ k', y ⟨k', c k'⟩ * w k' (b k')) ^ 1 * (y ⟨k, a⟩ / y ⟨k, c k⟩) =
        y ⟨k, a⟩ * w k (b k) * ∏ k' ∈ Finset.univ.erase k, y ⟨k', c k'⟩ * w k' (b k') := by
      rw [pow_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      field_simp
    rw [h]
    exact Subalgebra.mul_mem _ (hw k a (b k)) (prod_mem fun k' _ => hw k' (c k') (b k'))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
