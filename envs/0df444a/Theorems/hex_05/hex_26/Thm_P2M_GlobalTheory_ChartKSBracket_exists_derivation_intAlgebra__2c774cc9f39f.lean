-- Prove2me | Theorems.hex_05.hex_26.Thm_P2M_GlobalTheory_ChartKSBracket_exists_derivation_intAlgebra__2c774cc9f39f
-- name    : P2M_GlobalTheory_ChartKSBracket_exists_derivation_intAlgebra__2c774cc9f39f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:37:22.092997+00:00
-- url     : https://prove2.me/theorems/05262c11-fef5-5b98-9e90-0fcc3f29a2a3
-- title:
--   P2 M Global Theory Chart KSBracket exists derivation int Algebra  2c774cc9f39f: P2 M Global Theory Chart KSBracket exists derivation int Algebra  2c774cc9f39f
-- statement:
--   The P2 M Global Theory Chart KSBracket exists derivation int Algebra  2c774cc9f39f construction uses the P2 M Global Theory Chart KSBracket exists derivation int Algebra  2c774cc9f39f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerChartOfHeatOperators.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerChartOfHeatOperators.lean#L24-L27

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTanAtGTv
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerOfCommutingHeatOperatorsRaynaudStatement
import Definitions.hex_f0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerChartOfHeatOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartKSBracket

theorem P2M_GlobalTheory_ChartKSBracket_exists_derivation_intAlgebra__2c774cc9f39f {A : Type} [CommRing A] (inst : Algebra ℤ A) (D : @Derivation ℤ A A _ _ _ inst _ _) :
    ∃ D' : @Derivation ℤ A A _ _ _ (Ring.toIntAlgebra A) _ _, ⇑D' = ⇑D := by sorry

alias «GlobalTheory».«ChartKSBracket».«exists_derivation_intAlgebra'» := P2M_GlobalTheory_ChartKSBracket_exists_derivation_intAlgebra__2c774cc9f39f
