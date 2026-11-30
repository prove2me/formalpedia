-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartTie.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:11:59.296235+00:00
-- url     : https://prove2.me/submissions/0f1cfad8-0a15-4b7e-919c-a5238b6d487a

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Theorems.hex_cf.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_basic
import Theorems.hex_30.hex_83.Thm_GlobalTheory_T_prime_chart_existsUnique_point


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.ChartTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
  {c : κ} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.ChartTie
theorem _root_.solution (hT : CoordTie ℤ ξ x) (hc : x c ≠ 0) (Q : X.Opens → Prop)
    (hQ : ∀ p : Cpt ξ, InChart ξ x c p → ∃ V : X.Opens, p.1 ∈ V ∧ Q V) :
    ∃ (k : ℕ) (f g : Fin k → Ω), (∀ l, f l ∈ chartRing ℤ x c) ∧ (∀ l, g l ∈ chartRing ℤ x c) ∧
      ∑ l, g l * f l = 1 ∧
      ∀ l, ∃ V : X.Opens, Q V ∧ ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q (f l) → q.1 ∈ V := by
  classical
  let A := Algebra.adjoin ℤ (Set.range fun j => x j / x c)
  let T : Set A := {f | ∃ V : X.Opens, Q V ∧
    ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q (f : Ω) → q.1 ∈ V}
  have htop : Ideal.span T = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨p, ⟨hpc, hpu⟩, -⟩ := GlobalTheory.T.prime_chart_existsUnique_point X Ω ξ ℤ κ x hT c hc m hm.isPrime
    obtain ⟨V, hpV, hQV⟩ := hQ p hpc
    obtain ⟨f, hf, hfu, hfV⟩ := exists_basic hT hc hpc V hpV
    exact (hpu ⟨f, hf⟩).2 hfu (hle (Ideal.subset_span ⟨V, hQV, hfV⟩))
  obtain ⟨s, hsT, hs⟩ := (Ideal.span_eq_top_iff_finite T).1 htop
  let e := s.equivFin
  have h1 : (1 : A) ∈ Ideal.span (Set.range fun l : Fin s.card => ((e.symm l : s) : A)) := by
    have hr : (Set.range fun l : Fin s.card => ((e.symm l : s) : A)) = (s : Set A) := by
      ext y
      constructor
      · rintro ⟨l, rfl⟩
        exact (e.symm l).2
      · intro hy
        exact ⟨e ⟨y, hy⟩, by simp⟩
    rw [hr, hs]
    trivial
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
  refine ⟨s.card, fun l => (((e.symm l : s) : A) : Ω), fun l => (g l : Ω), fun l => ((e.symm l : s) : A).2,
    fun l => (g l).2, ?_, fun l => hsT (e.symm l).2⟩
  have h2 := congrArg (Subtype.val) hg
  simpa using h2
end GlobalTheory.CompanionTheory.Ar.ChartTie
