-- Prove2me | Theorems.hex_11.hex_54.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_psTrunc__c43d8a44e842
-- name    : P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_psTrunc__c43d8a44e842
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:04:22.10513+00:00
-- url     : https://prove2.me/theorems/1154e0eb-de84-53c6-83b3-02b4abbae6d2
-- title:
--   P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff ps Trunc  c43d8a44e842: P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff ps Trunc  c43d8a44e842
-- statement:
--   The P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff ps Trunc  c43d8a44e842 construction uses the P2 M Formalism Main Notions Moduli Integral Charts H1 Lin Eig coeff ps Trunc  c43d8a44e842 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/LinEig.lean#L87-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/LinEig.lean#L87-L101

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_ef.hex_a3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegreeOneStatement
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {S : Type} [CommRing S] {κ : Type}

theorem P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_psTrunc__c43d8a44e842 {ιt : Type} [Fintype ιt] [DecidableEq ιt] (m : ℕ) (f : MvPowerSeries ιt S) (e : ιt →₀ ℕ)
    (he : e.degree ≤ m) : MvPolynomial.coeff e (psTrunc m f) = MvPowerSeries.coeff e f := by sorry

alias «Formalism».«MainNotions».«ModuliIntegralCharts».«H1».«LinEig».«coeff_psTrunc'» := P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_psTrunc__c43d8a44e842
