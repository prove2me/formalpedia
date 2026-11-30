-- Prove2me | Theorems.hex_1b.hex_88.Thm_UpperTheory_Reformulated_B_Ga4_exists_value_basis
-- name    : UpperTheory.Reformulated.B.Ga4.exists_value_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:24.261543+00:00
-- url     : https://prove2.me/theorems/1b88f503-a6e0-4001-8191-c5542f7d18b9
-- title:
--   Ga4: exists value basis
-- statement:
--   The Ga4 construction uses the exists value basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsValueBasis.lean#L204-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsValueBasis.lean#L204-L265

import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_7f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FormallySmoothSurjectiveDerivation
import Definitions.hex_9a.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FormallySmoothSectionStalk
import Definitions.hex_b4.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OneLeftCongr
import Definitions.hex_33.hex_95.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanLinearIndependentBase
import Definitions.hex_0a.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsValueBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ga4.exists_value_basis :
    ∀ {X : AlgebraicGeometry.Scheme} {Ω : Type} [inst : Field Ω]
    {ξ : AlgebraicGeometry.Spec (CommRingCat.of Ω) ⟶ X} {G : CategoryTheory.Over X} [inst_1 : CategoryTheory.GrpObj G]
    {Li : Type} [inst_2 : AddCommGroup Li] [inst_3 : _root_.Module Ω Li] [CategoryTheory.IsCommMonObj G]
    [AlgebraicGeometry.Smooth G.hom],
    GlobalTheory.CompanionTheory.Ar.IsCptGen ξ →
      ∀ (M : GlobalTheory.CompanionTheory.Ar.LieModel G ξ Li) (z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp ℂ ⟶ X)
        (h : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ GlobalTheory.CompanionTheory.Ar.centre z) {V I : Type} [inst_6 : AddCommGroup V] [inst_7 : _root_.Module ℂ V]
        (Mz : GlobalTheory.CompanionTheory.Ar.LieModel G z V) [Fintype I] (F : I → Li),
        LinearIndependent Ω F →
          M.lat ⟨GlobalTheory.CompanionTheory.Ar.centre z, h⟩ = Submodule.span (↥(GlobalTheory.CompanionTheory.Ar.regAt ξ ⟨GlobalTheory.CompanionTheory.Ar.centre z, h⟩)) (Set.range F) →
            ∃ (y : Module.Basis I ℂ V),
              ∀ (j : I),
                M.ValAt z (F j)
                  (Mz.pt
                    ((y : I → V)
                      j)) := by sorry
