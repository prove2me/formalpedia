-- Prove2me | Theorems.hex_3e.hex_02.Thm_GlobalTheory_CMFaithful_linearIndependent_actTate
-- name    : GlobalTheory.CMFaithful.linearIndependent_actTate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:45:50.312592+00:00
-- url     : https://prove2.me/theorems/3e0228f8-a35b-5af9-abdc-38ad22f6695a
-- title:
--   CMFaithful: linear Independent act Tate
-- statement:
--   The CMFaithful construction uses the linear Independent act Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentNumberFieldEndomorphismsTateMod.lean#L23-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentNumberFieldEndomorphismsTateMod.lean#L23-L103

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_f8.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateModuleLevelComponentEqOfCardTorsionStatement
import Definitions.hex_c7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEndomorphismPowLevelComponentEqOneOfRelationStatement
import Definitions.hex_d3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibleAlgClosureOfKillsTorsionSepClosedStatement
import Definitions.hex_c1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdCoordsOfDefiniteParallelogramFormStatement
import Definitions.hex_f8.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundleStatement
import Definitions.hex_07.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfActsTriviallyAbelianVarietyAlgClosureStatement
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntExistsLevelNotDvdMulLiftStatement
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentNumberFieldEndomorphismsTateMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CMFaithful

theorem GlobalTheory.CMFaithful.linearIndependent_actTate : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → (∃ d : ℕ, 0 < d ∧ SmoothOfRelativeDimension d A.hom) → ∀ (F : Type) [Field F] [NumberField F] (O : Type) [CommRing O] [Algebra O F] [IsFractionRing O F] (α : OAct O A) (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (n : ℕ) (a : Fin n → O), LinearIndependent ℚ (fun i => algebraMap O F (a i)) → LinearIndependent ℤ_[l] (fun i => actTate α.toRingAct l (ptOver K Ω) (a i)) := by sorry
