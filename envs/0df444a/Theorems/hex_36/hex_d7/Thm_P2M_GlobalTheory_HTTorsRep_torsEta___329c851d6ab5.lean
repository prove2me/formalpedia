-- Prove2me | Theorems.hex_36.hex_d7.Thm_P2M_GlobalTheory_HTTorsRep_torsEta___329c851d6ab5
-- name    : P2M_GlobalTheory_HTTorsRep_torsEta___329c851d6ab5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:32.039004+00:00
-- url     : https://prove2.me/theorems/36d763f9-6dff-5132-8847-6867d3d01936
-- title:
--   P2 M Global Theory HTTors Rep tors Eta   329c851d6ab5: P2 M Global Theory HTTors Rep tors Eta   329c851d6ab5
-- statement:
--   The P2 M Global Theory HTTors Rep tors Eta   329c851d6ab5 construction uses the P2 M Global Theory HTTors Rep tors Eta   329c851d6ab5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionSubgroupSchemes.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionSubgroupSchemes.lean#L64-L64

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_34.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupSchemes
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTTorsRep
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] (n : ℕ)

theorem P2M_GlobalTheory_HTTorsRep_torsEta___329c851d6ab5 : torsEta n ≫ torsion.ι A n = η[A] := by sorry

alias «GlobalTheory».«HTTorsRep».«torsEta_ι» := P2M_GlobalTheory_HTTorsRep_torsEta___329c851d6ab5
