-- Prove2me | solution 1 for PositivityTheory.RgHe3.KIrreducibleExistence.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:11:29.456884+00:00
-- url     : https://prove2.me/submissions/72b8a08a-56a8-4677-9c2d-74d9c65c4fe5

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_95.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
import Theorems.hex_82.hex_22.Thm_PositivityTheory_RgHe3_KIrreducibleExistence_khw_proj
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
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.KIrreducibleExistence
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.RgHe3.KIrreducibleExistence
theorem _root_.solution (hU : IsInfUnitary ε E) (F : Submodule ℂ M) (hF : FiniteDimensional ℂ F)
    (hFk : IsKStableSub ε E F) (L : Fin n → ℝ) (y : M) (hyF : y ∈ F) (hy0 : y ≠ 0) (hy : IsKHWVec ε E L y) :
    ∃ V : Submodule ℂ M, V ≤ F ∧ IsKIrrHW ε E L V := by
  classical
  have hKU := isKUnitary_of_isInfUnitary hU
  let P : ℕ → Prop := fun k => ∃ S : Submodule ℂ M, S ≤ F ∧ IsKStableSub ε E S ∧ Module.finrank ℂ S = k ∧
    ∃ w ∈ S, w ≠ 0 ∧ IsKHWVec ε E L w
  have hP : ∃ k, P k := ⟨_, F, le_rfl, hFk, rfl, y, hyF, hy0, hy⟩
  obtain ⟨S, hSF, hSk, hSr, w, hwS, hw0, hw⟩ := Nat.find_spec hP
  have hmin : ∀ S' : Submodule ℂ M, S' ≤ F → IsKStableSub ε E S' → (∃ w ∈ S', w ≠ 0 ∧ IsKHWVec ε E L w) →
      Nat.find hP ≤ Module.finrank ℂ S' := fun S' h1 h2 h3 => Nat.find_min' hP ⟨S', h1, h2, rfl, h3⟩
  have hSfd : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSF
  refine ⟨S, hSF, hSfd, hSk, fun S' hS'S hS'k => ?_, w, hwS, hw0, hw⟩
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  have hS'fd : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hS'S
  have hlt : S' < S := lt_of_le_of_ne hS'S h2
  by_cases hw1 : S'.starProjection w = 0
  · have hwo : w ∈ S'ᗮ := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := S') w
      rwa [hw1, sub_zero] at this
    set T : Submodule ℂ M := S'ᗮ ⊓ S with hT
    have hTk : IsKStableSub ε E T := fun a b h v hv =>
      ⟨orthogonal_kStable hKU hS'k a b h v hv.1, hSk a b h v hv.2⟩
    have hTS : T < S := by
      refine lt_of_le_of_ne inf_le_right fun hTe => h1 ?_
      have hle : S' ≤ S'ᗮ := hS'S.trans (hTe ▸ inf_le_left)
      exact (Submodule.orthogonal_disjoint S').eq_bot_of_le hle
    have h3 := hmin T (inf_le_right.trans hSF) hTk ⟨w, ⟨hwo, hwS⟩, hw0, hw⟩
    have h4 := Submodule.finrank_lt_finrank_of_lt hTS
    omega
  · have h3 := hmin S' (hS'S.trans hSF) hS'k
      ⟨S'.starProjection w, Submodule.starProjection_apply_mem S' w, hw1, khw_proj hKU hS'k hw⟩
    have h4 := Submodule.finrank_lt_finrank_of_lt hlt
    omega
end PositivityTheory.RgHe3.KIrreducibleExistence
