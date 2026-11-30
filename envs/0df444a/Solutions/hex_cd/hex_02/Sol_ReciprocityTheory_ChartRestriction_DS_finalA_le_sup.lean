-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.finalA_le_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:09:52.672456+00:00
-- url     : https://prove2.me/submissions/143834f1-05e0-401f-9b90-9e848fcceed8

import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
import Theorems.hex_c7.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_exists_irr_sub_of_khw
import Theorems.hex_be.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_exists_khw
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_orthogonal_kStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E) (G : Submodule ℂ M)
    (T : (Fin n → ℝ) → Submodule ℂ M) (hTk : ∀ μ, IsKStableSub ε E (T μ))
    (hTG : ∀ μ, ∀ w ∈ G, IsKHWVec ε E μ w → w ∈ T μ) (F : Finset (Fin n → ℝ)) :
    ∀ (m : ℕ) (W : Submodule ℂ M), Module.finrank ℂ W = m → FiniteDimensional ℂ W → W ≤ G →
      IsKStableSub ε E W → (∀ w ∈ W, w ≠ 0 → ∀ μ, IsKHWVec ε E μ w → μ ∈ F) → W ≤ F.sup T := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W hm hfd hWG hWk hWF
  by_cases hW0 : W = ⊥
  · rw [hW0]
    exact bot_le
  obtain ⟨y, hyW, hy0, μ, hy⟩ := exists_khw hE (isKUnitary_of_isInfUnitary hU) hfd hWk hW0
  obtain ⟨S', hS'W, hyS', hS'⟩ := exists_irr_sub_of_khw hE hU W hfd hWk hyW hy0 hy
  have hμF : μ ∈ F := hWF y hyW hy0 μ hy
  have hS'T : S' ≤ T μ := by
    have hst : IsKStableSub ε E (S' ⊓ T μ) := fun a b hab v hv =>
      Submodule.mem_inf.2 ⟨hS'.2.1 a b hab v (Submodule.mem_inf.1 hv).1,
        hTk μ a b hab v (Submodule.mem_inf.1 hv).2⟩
    rcases hS'.2.2.1 (S' ⊓ T μ) inf_le_left hst with h | h
    · exfalso
      have hyI : y ∈ S' ⊓ T μ := Submodule.mem_inf.2 ⟨hyS', hTG μ y (hWG hyW) hy⟩
      rw [h, Submodule.mem_bot] at hyI
      exact hy0 hyI
    · rw [← h]
      exact inf_le_right
  haveI : FiniteDimensional ℂ S' := hS'.1
  haveI : FiniteDimensional ℂ W := hfd
  have hW'W : S'ᗮ ⊓ W ≤ W := inf_le_right
  have hlt : S'ᗮ ⊓ W < W := by
    refine lt_of_le_of_ne hW'W fun heq => hy0 ?_
    have hyW' : y ∈ S'ᗮ ⊓ W := by
      rw [heq]
      exact hyW
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hyS' (Submodule.mem_inf.1 hyW').1)
  have hfd' : FiniteDimensional ℂ (S'ᗮ ⊓ W : Submodule ℂ M) := Submodule.finiteDimensional_of_le hW'W
  have hk' : IsKStableSub ε E (S'ᗮ ⊓ W) := fun a b hab v hv =>
    Submodule.mem_inf.2 ⟨orthogonal_kStable (isKUnitary_of_isInfUnitary hU) hS'.2.1 a b hab v
      (Submodule.mem_inf.1 hv).1, hWk a b hab v (Submodule.mem_inf.1 hv).2⟩
  have key : S'ᗮ ⊓ W ≤ F.sup T :=
    ih _ (by rw [← hm]; exact Submodule.finrank_lt_finrank_of_lt hlt) (S'ᗮ ⊓ W) rfl hfd' (hW'W.trans hWG) hk'
      (fun w hw hw0 ν hν => hWF w (hW'W hw) hw0 ν hν)
  rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hS'W]
  exact sup_le (hS'T.trans (Finset.le_sup (f := T) hμF)) key
end ReciprocityTheory.ChartRestriction.DS
