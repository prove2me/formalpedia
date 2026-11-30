-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.exists_prime_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:31:19.203478+00:00
-- url     : https://prove2.me/submissions/fab20f65-c56c-4df9-b1fd-5892593e3c26

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
import Theorems.hex_bf.hex_69.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isPrime_of_hom
import Theorems.hex_ae.hex_6f.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ker_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution [IsNoetherianRing R] {G : GMod B R k} (hG : G.IsGr 𝒜)
    [Nontrivial G.M] :
    ∃ (d : Deg k) (x : G.M), x ∈ G.gr d ∧
      Ideal.IsPrime (LinearMap.ker (LinearMap.toSpanSingleton R G.M x)) := by
  classical
  let := hG.internal.chooseDecomposition
  let S : Set (Ideal R) := {I | ∃ (d : Deg k) (x : G.M), x ∈ G.gr d ∧ x ≠ 0 ∧
    I = LinearMap.ker (LinearMap.toSpanSingleton R G.M x)}
  have hS : S.Nonempty := by
    by_contra hcon
    have hall : ∀ (d : Deg k) (x : G.M), x ∈ G.gr d → x = 0 := by
      intro d x hx
      by_contra hx0
      exact hcon ⟨_, d, x, hx, hx0, rfl⟩
    obtain ⟨y, hy⟩ := exists_ne (0 : G.M)
    apply hy
    rw [← DirectSum.sum_support_decompose G.gr y]
    exact Finset.sum_eq_zero (fun m _ => hall m _ (SetLike.coe_mem _))
  obtain ⟨I, ⟨d, x, hx, hx0, rfl⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := R) (M := R)).2 inferInstance S hS
  refine ⟨d, x, hx, isPrime_of_hom 𝒜 (ker_hom 𝒜 hG hx) ?_ ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ LinearMap.ker (LinearMap.toSpanSingleton R G.M x) := by
      rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hx0 h1
  · rintro a b ⟨i, ha⟩ _ hab
    by_cases hax : a • x = 0
    · left
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hax
    · right
      have hle : LinearMap.ker (LinearMap.toSpanSingleton R G.M x) ≤
          LinearMap.ker (LinearMap.toSpanSingleton R G.M (a • x)) := by
        intro c hc
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hc ⊢
        rw [smul_comm, hc, smul_zero]
      have heq := eq_of_le_of_not_lt hle
        (hmax _ ⟨i + d, a • x, hG.smul_mem ha hx, hax, rfl⟩)
      rw [heq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_smul, mul_comm]
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hab
      exact hab
end Formalism.MainNotions.V.Pf.V2.Calc
