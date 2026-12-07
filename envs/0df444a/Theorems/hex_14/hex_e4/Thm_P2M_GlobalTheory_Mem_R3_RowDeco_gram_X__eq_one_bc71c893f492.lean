-- Prove2me | Theorems.hex_14.hex_e4.Thm_P2M_GlobalTheory_Mem_R3_RowDeco_gram_X__eq_one_bc71c893f492
-- name    : P2M_GlobalTheory_Mem_R3_RowDeco_gram_X__eq_one_bc71c893f492
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:38.937206+00:00
-- url     : https://prove2.me/theorems/14e490bd-f115-5539-9b9d-6abb3f96b443
-- title:
--   P2 M Global Theory Mem R3 Row Deco gram X  eq one bc71c893f492: P2 M Global Theory Mem R3 Row Deco gram X  eq one bc71c893f492
-- statement:
--   The P2 M Global Theory Mem R3 Row Deco gram X  eq one bc71c893f492 construction uses the P2 M Global Theory Mem R3 Row Deco gram X  eq one bc71c893f492 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori.lean#L19-L24

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_67.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoRawMulLevelIwahoriReduction
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTupQEqOneIff
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowDeco
open GlobalTheory.Mem.R3.RowAd
variable (X : Stages) {px : PreX X.B.toPre} (I : Col2.ColIn X.B px)

theorem P2M_GlobalTheory_Mem_R3_RowDeco_gram_X__eq_one_bc71c893f492 (hI : I.Ok) : X.toD7.sp.X'.gram = 1 := by sorry

alias «GlobalTheory».«Mem».«R3».«RowDeco».«gram_X'_eq_one» := P2M_GlobalTheory_Mem_R3_RowDeco_gram_X__eq_one_bc71c893f492
