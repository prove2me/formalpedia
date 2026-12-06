-- Prove2me | Theorems.hex_40.hex_36.Thm_PositivityTheory_HtPt_Cocp_cocycle_p
-- name    : PositivityTheory.HtPt.Cocp.cocycle_p
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:57:40.60675+00:00
-- url     : https://prove2.me/theorems/403691be-becb-57a5-9dde-e6e7d5be5980
-- title:
--   Cocp: cocycle p
-- statement:
--   The Cocp construction uses the cocycle p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CocpMain.lean#L20-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CocpMain.lean#L20-L83

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_b3.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishesStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_e9.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
import Definitions.hex_b8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitsMulRelationRearrangeCommRing
import Definitions.hex_91.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestrictionStatement
import Definitions.hex_7e.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PderivZeroOfJetPthPowerDiffStatement
import Definitions.hex_8d.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CocpMain
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cocp

theorem PositivityTheory.HtPt.Cocp.cocycle_p : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X0 : Scheme.{0}) (t : SAB H X0) (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 1 ≤ p) (x : Sp k ⟶ X0) (d : ℕ) (g : GermAt t x d) (w : Fin d → k), alpha g.B p (fun i => w i ^ p) = 0 → ∃ c : LB.Gen (Out.translDiff t.G t.PP.L (homAt x (toFirst k p hp) ≫ (homAt x (jetSubstP p fun q : Fin 1 × Fin d => MvPolynomial.C (w q.2) * MvPolynomial.X ()) ≫ g.x p : overAt x (Jet k Unit p) ⟶ t.G))), c.IsGen := by sorry
