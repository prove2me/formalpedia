-- Prove2me | Theorems.hex_2b.hex_a5.Thm_GlobalTheory_TransPullCompare_typings_equiv
-- name    : GlobalTheory.TransPullCompare.typings_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:40.479107+00:00
-- url     : https://prove2.me/theorems/2ba5c93d-3976-552e-8ba7-a1370a6ac147
-- title:
--   Trans Pull Compare: typings equiv
-- statement:
--   The Trans Pull Compare construction uses the typings equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTranslatedPullOfIsTransPull.lean#L607-L617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTranslatedPullOfIsTransPull.lean#L607-L617

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
open GlobalTheory GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)

theorem GlobalTheory.TransPullCompare.typings_equiv (hA : IsAbelianScheme A) (φ : A ⟶ A) [IsMonHom φ] (T : Over X) :
    (∀ a b : ℤ, (∃ β : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![a, -b]), β.IsGen) →
      ∀ (s : LB.Sec (LPow A L.L b T)) (s' : LB.Sec (LPow A L.L a T)),
        IsEndPull L φ a b s s' ↔ IsNormPull A L φ a b s s') ∧
    (∀ (N : ℕ) (b : T ⟶ A) (s s' : LB.Sec (LPow A L.L (N : ℤ) T)),
      IsSymTranslate L N b s s' ↔ Odd N ∧ IsSymAct A L N b s s') ∧
    ∀ N : ℕ, (∃ β : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![(N : ℤ), -1]), β.IsGen) →
      ∀ (b : T ⟶ A) (s : LB.Sec (LPow A L.L 1 T)) (hh : LB.Sec (LPow A L.L (N : ℤ) T)),
        IsTranslatedPull L φ N b s hh ↔ Odd N ∧ IsTransPull A L φ N s b hh := by sorry
