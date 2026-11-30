-- Prove2me | Theorems.hex_48.hex_62.Thm_GlobalTheory_T_isEigenvectorAt_of_model
-- name    : GlobalTheory.T.isEigenvectorAt_of_model
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:41:02.400651+00:00
-- url     : https://prove2.me/theorems/48621fa8-d57f-502c-af60-d0a3662e26a9
-- title:
--   T: is Eigenvector At of model
-- statement:
--   The T construction uses the is Eigenvector At of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsEigenvectorAtOfModelStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsEigenvectorAtOfModelStatement.lean#L16-L17

import Mathlib
import Definitions.hex_93.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsEigenvectorAtOfModel
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_16.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsEigenvectorAtOfModelStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isEigenvectorAt_of_model : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K : Type) [Field K] [NumberField K] [Algebra c.F K] (x : Sp K ⟶ Xo.X) (t₀ : SAB H (Sp K)) (B : SAB H (Sp (𝓞 K))) (m : SABMap t₀ Xo.univ.t x) (m' : SABMap t₀ B (spMap (algebraMap (𝓞 K) K))) (τ : E →+* ℂ) (w : epsR K ⟶ t₀.G), (∀ a : 𝓞 E, ∃ w' : epsR K ⟶ t₀.G, IsLieComb ![LamF.labK c K τ (a : E)] ![w] w' ∧ w.left ≫ m'.φ ≫ (B.act.act a).left = w'.left ≫ m'.φ) → IsEigAt c τ (w.left ≫ m.φ) := by sorry
