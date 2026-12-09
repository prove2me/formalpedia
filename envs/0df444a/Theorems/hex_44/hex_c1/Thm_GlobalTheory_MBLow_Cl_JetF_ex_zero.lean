-- Prove2me | Theorems.hex_44.hex_c1.Thm_GlobalTheory_MBLow_Cl_JetF_ex_zero
-- name    : GlobalTheory.MBLow.Cl.JetF.ex_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:56:11.742482+00:00
-- url     : https://prove2.me/theorems/44c1ba16-24ba-503e-afd4-4a47f5ebfdc3
-- title:
--   Jet F: ex zero
-- statement:
--   The Jet F construction uses the ex zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyMemberTangentValueEqFirstJet.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyMemberTangentValueEqFirstJet.lean#L110-L113

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyMemberTangentValueEqFirstJet
import Theorems.hex_29.hex_6a.Thm_GlobalTheory_CM_HermWeil_ex_zero
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ca.hex_77.Thm_GlobalTheory_KS_TangentAt_ex_zero
import Theorems.hex_42.hex_b9.Thm_GlobalTheory_OriginValue_ex_zero
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_PowUnif_ex_zero
import Theorems.hex_27.hex_6d.Thm_GlobalTheory_SharpObj_ex_zero
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_77.hex_0f.Thm_GlobalTheory_ThetaClassical_ex_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.JetF
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} [Algebra (FractionRing R) ℂ] {N : NumD ℂ} {g : ℕ}
  (ν : NumOf D ℂ N) (d : AB N.toNumB g)

theorem GlobalTheory.MBLow.Cl.JetF.ex_zero : d.ex 0 = 1 := by sorry
