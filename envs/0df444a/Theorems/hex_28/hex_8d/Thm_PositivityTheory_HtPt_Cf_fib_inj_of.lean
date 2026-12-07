-- Prove2me | Theorems.hex_28.hex_8d.Thm_PositivityTheory_HtPt_Cf_fib_inj_of
-- name    : PositivityTheory.HtPt.Cf.fib_inj_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:35.240484+00:00
-- url     : https://prove2.me/theorems/288d8064-bf02-5704-add6-10f0d78d7e02
-- title:
--   Cf: fib inj of
-- statement:
--   The Cf construction uses the fib inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMapOfCancel.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMapOfCancel.lean#L20-L28

import Definitions.hex_5c.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LbIsoPullPull
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_1b.hex_b9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ActGeneratorZero
import Definitions.hex_ae.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcInjAlg
import Definitions.hex_04.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricToTangentPowerFreeStatement
import Definitions.hex_f9.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermBaseChangeStatement
import Definitions.hex_02.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUniqueStatement
import Definitions.hex_cf.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermsIsomorphicStatement
import Definitions.hex_56.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentPowerFreeConjInjectiveStatement
import Definitions.hex_07.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormalGermOpenAffineStatement
import Definitions.hex_5e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMapOfCancel
import Theorems.hex_82.hex_6b.Thm_GlobalTheory_CompanionTheory_Relay_formal_germ_base_change
import Theorems.hex_8f.hex_2b.Thm_GlobalTheory_CompanionTheory_Relay_geometric_to_tangent_power_free
import Theorems.hex_ff.hex_df.Thm_GlobalTheory_CompanionTheory_Relay_tangent_power_free_conj_injective
import Theorems.hex_44.hex_7a.Thm_GlobalTheory_T_formal_germ_base_change
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_T_geometric_to_tangent_power_free
import Theorems.hex_73.hex_8d.Thm_GlobalTheory_T_tangent_power_free_conj_injective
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cf

theorem PositivityTheory.HtPt.Cf.fib_inj_of (htan : type_of% @GlobalTheory.T.geometric_to_tangent_power_free) (hbc : type_of% @GlobalTheory.T.formal_germ_base_change)
    (hinj : type_of% @GlobalTheory.T.tangent_power_free_conj_injective) : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X0 : Scheme.{0}) (t : SAB H X0), PowFns t → ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X0) (d : ℕ) (g : GermAt t x d), FibPF t (x (IsLocalRing.closedPoint k)) → ConjInj g.B p := by sorry
