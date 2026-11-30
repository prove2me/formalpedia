-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieValue.chartMonomial_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:53:55.64195+00:00
-- url     : https://prove2.me/submissions/b331dfa2-81a1-4d8c-8f7a-a684e67ee812

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_5a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieValue
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.TieValue
theorem _root_.solution (j : ∀ k, J k) (d : K → ℕ) : IsMultiHomog (chartMonomial j d) d := by
  classical
  have e : chartMonomial j d =
      MvPolynomial.monomial (∑ k, Finsupp.single (⟨k, j k⟩ : Σ k, J k) (d k)) (1 : ℤ) := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun k _ => MvPolynomial.X_pow_eq_monomial
  intro m hm k
  rw [e] at hm
  have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm'
  simp only [Finsupp.finset_sum_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single (j k)]
    · simp
    · intro i _ hi
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hi (eq_of_heq (Sigma.mk.inj h).2).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro k' _ hk
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, if_neg]
    intro h
    exact hk (congrArg Sigma.fst h)
  · intro h
    exact absurd (Finset.mem_univ _) h
end GlobalTheory.CompanionTheory.Ar.TieValue
