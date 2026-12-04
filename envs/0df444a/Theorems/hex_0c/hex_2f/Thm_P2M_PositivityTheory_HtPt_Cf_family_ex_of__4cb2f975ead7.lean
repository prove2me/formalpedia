-- Prove2me | Theorems.hex_0c.hex_2f.Thm_P2M_PositivityTheory_HtPt_Cf_family_ex_of__4cb2f975ead7
-- name    : P2M_PositivityTheory_HtPt_Cf_family_ex_of__4cb2f975ead7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:20:10.745583+00:00
-- url     : https://prove2.me/theorems/0c2f517c-b6b6-5921-8b99-758339dc8bc6
-- title:
--   P2 M Positivity Theory Ht Pt Cf family ex of  4cb2f975ead7: P2 M Positivity Theory Ht Pt Cf family ex of  4cb2f975ead7
-- statement:
--   The P2 M Positivity Theory Ht Pt Cf family ex of  4cb2f975ead7 construction uses the P2 M Positivity Theory Ht Pt Cf family ex of  4cb2f975ead7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMapOfCancel.lean#L61-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMapOfCancel.lean#L61-L122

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
import Theorems.hex_ab.hex_4f.Thm_GlobalTheory_CompanionTheory_Relay_exists_formal_germ_open_affine
import Theorems.hex_82.hex_6b.Thm_GlobalTheory_CompanionTheory_Relay_formal_germ_base_change
import Theorems.hex_9d.hex_bb.Thm_GlobalTheory_T_exists_formal_germ_open_affine
import Theorems.hex_44.hex_7a.Thm_GlobalTheory_T_formal_germ_base_change
import Theorems.hex_3c.hex_bf.Thm_GlobalTheory_T_formal_germ_dimension_unique
import Theorems.hex_6d.hex_77.Thm_GlobalTheory_T_formal_germs_isomorphic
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

theorem P2M_PositivityTheory_HtPt_Cf_family_ex_of__4cb2f975ead7 (hfib : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X0 : Scheme.{0}) (t : SAB H X0), PowFns t → ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X0) (d : ℕ) (g : GermAt t x d), FibPF t (x (IsLocalRing.closedPoint k)) → ConjInj g.B p)
    (hbc : type_of% @GlobalTheory.T.formal_germ_base_change) (huniv : type_of% @GlobalTheory.T.formal_germ_dimension_unique) (hiso : type_of% @GlobalTheory.T.formal_germs_isomorphic)
    (haff : type_of% @GlobalTheory.T.exists_formal_germ_open_affine) : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X0 : Scheme.{0}) (t : SAB H X0), PowFns t → ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (C : ACurve K) (z : Sp K ⟶ X0) (Y : CurveIn C z), (∀ i, FibPF t (GlobalTheory.CompanionTheory.Ar.centre (Y.x i))) → ∃ (d : ℕ) (F : Family C p d (𝓞 E)) (g : GermAt t z d), g.B = F.B ∧ ∀ i, ∃ gi : GermAt t (Y.x i) d, ∀ l, IsCombAtG t z g.tg (fun j => lin (F.φ i) 1 j l) (spMap (GlobalTheory.CompanionTheory.Ar.dualMap (C.v i).valuationSubring.subtype) ≫ gi.tg l) := by sorry

alias «PositivityTheory».«HtPt».«Cf».«family_ex_of'» := P2M_PositivityTheory_HtPt_Cf_family_ex_of__4cb2f975ead7
