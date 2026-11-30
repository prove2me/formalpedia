-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_sum_prod_le_5240ad7f63cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:32.341142+00:00
-- url     : https://prove2.me/submissions/d180967b-09f7-4c67-b2e2-94317a3cc43f

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Theorems.hex_5e.hex_99.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_psi_nonneg_5eb58b516430
import Theorems.hex_7a.hex_73.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_finsum_le_985923b439c7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {α ι κ : Type} [Fintype ι] [Fintype κ] (Λ : ι → AddSubgroup (κ → ℂ))
    (hΛ : ∀ i, ∀ x ∈ Λ i, x ≠ 0 → 1 ≤ ∏ v, ‖x v‖) (S : Finset α) (x : α → ι → κ → ℂ)
    (hx : ∀ Z ∈ S, ∀ i, x Z i ∈ Λ i) (hinj : ∀ Z ∈ S, ∀ Z' ∈ S, x Z = x Z' → Z = Z') :
    ∑ Z ∈ S, ∏ i, sumOfSquaredModuli (x Z i) ≤ ((41 : ℝ) ^ Fintype.card κ) ^ Fintype.card ι := by
  set T : ι → Finset (κ → ℂ) := fun i => S.image (fun Z => x Z i) with hT
  have e1 : ∑ Z ∈ S, ∏ i, sumOfSquaredModuli (x Z i) = ∑ y ∈ S.image x, ∏ i, sumOfSquaredModuli (y i) :=
    (Finset.sum_image (f := fun y : ι → κ → ℂ => ∏ i, sumOfSquaredModuli (y i)) (fun Z hZ Z' hZ' h => hinj Z hZ Z' hZ' h)).symm
  have sub : S.image x ⊆ Fintype.piFinset T := by
    intro y hy
    obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun i => Finset.mem_image.2 ⟨Z, hZ, rfl⟩
  have e2 : ∑ y ∈ S.image x, ∏ i, sumOfSquaredModuli (y i) ≤ ∑ y ∈ Fintype.piFinset T, ∏ i, sumOfSquaredModuli (y i) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun y _ _ => Finset.prod_nonneg fun i _ => rows_psi_nonneg _
  have e3 : ∑ y ∈ Fintype.piFinset T, ∏ i, sumOfSquaredModuli (y i) = ∏ i, ∑ y ∈ T i, sumOfSquaredModuli y :=
    (Finset.prod_univ_sum T (fun _ y => sumOfSquaredModuli y)).symm
  rw [e1]
  refine e2.trans ?_
  rw [e3]
  calc ∏ i, ∑ y ∈ T i, sumOfSquaredModuli y ≤ ∏ _i : ι, (41 : ℝ) ^ Fintype.card κ :=
        Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun y _ => rows_psi_nonneg y) fun i _ =>
          rows_finsum_le (Λ i) (hΛ i) (T i) fun y hy => by
            obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.1 hy
            exact hx Z hZ i
    _ = ((41 : ℝ) ^ Fintype.card κ) ^ Fintype.card ι := by
        rw [Finset.prod_const, Finset.card_univ]
end Formalism.MainNotions.BridgeLemma₂
