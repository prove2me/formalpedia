-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.tw_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:52.223193+00:00
-- url     : https://prove2.me/submissions/d8f520f1-1c7c-42ca-b398-be208b4ce6ce

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_27.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRankStatement
import Definitions.hex_4d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FreeIntOfProjectiveRingOfIntegers
import Definitions.hex_c5.hex_b3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGPadic
import Definitions.hex_f0.hex_41.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_Imports
import Theorems.hex_66.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_finite_int_of_finite_ringOfIntegers
import Theorems.hex_8b.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_free_int_of_projective_ringOfIntegers
import Theorems.hex_45.hex_3e.Thm_GlobalTheory_T_padic_isometry_equivariance
import Theorems.hex_af.hex_0a.Thm_GlobalTheory_T_pro_isometry_of_local_isometries
import Theorems.hex_4f.hex_91.Thm_GlobalTheory_T_twisted_module_finite_projective_rank
import Theorems.hex_49.hex_80.Thm_PositivityTheory_UnitarySelfGeneration_tw_g_padic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : HostAut H), Nonempty (TwIso D g) := by
  intro E _ _ _ H D g
  have := D.fin
  have := D.proj
  obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.twisted_module_finite_projective_rank (𝓞 E) g.s D.La
  have := finite_int_of_finite_ringOfIntegers E D.La
  have := finite_int_of_finite_ringOfIntegers E (TwMod g.s D.La)
  have := free_int_of_projective_ringOfIntegers E D.La
  have := free_int_of_projective_ringOfIntegers E (TwMod g.s D.La)
  refine GlobalTheory.T.pro_isometry_of_local_isometries (𝓞 E) D.La (TwMod g.s D.La) D.EF (twForm D g) fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, k1, k2⟩ := tw_g_padic E H.bar H.bar_eq H.unram p D.La (TwMod g.s D.La) D.EF (twForm D g) h3.symm D.alt
    D.unimod D.adj D.alt D.unimod fun a x y => (D.adj (g.s a) x y).trans (by rw [← g.s_bar]; rfl)
  exact GlobalTheory.T.padic_isometry_equivariance p (𝓞 E) D.La (TwMod g.s D.La) D.EF (twForm D g) φ k1 k2
end PositivityTheory.UnitarySelfGeneration
