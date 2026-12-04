-- Prove2me | Theorems.hex_40.hex_a3.Thm_P2M_GlobalTheory_PolUnitary_tri_add__2b65d0c5e7e8
-- name    : P2M_GlobalTheory_PolUnitary_tri_add__2b65d0c5e7e8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:33.903467+00:00
-- url     : https://prove2.me/theorems/40a3bf67-9a27-5e0c-868a-ea84b6a998e7
-- title:
--   P2 M Global Theory Pol Unitary tri add  2b65d0c5e7e8: P2 M Global Theory Pol Unitary tri add  2b65d0c5e7e8
-- statement:
--   The P2 M Global Theory Pol Unitary tri add  2b65d0c5e7e8 construction uses the P2 M Global Theory Pol Unitary tri add  2b65d0c5e7e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPolynomialCoefficientsEq.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPolynomialCoefficientsEq.lean#L14-L30

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.PolUnitary

theorem P2M_GlobalTheory_PolUnitary_tri_add__2b65d0c5e7e8 (i j : ℕ) : (i + j) * (i + j - 1) / 2 + i * (i - 1) / 2 = j * (j - 1) / 2 + (i + j - 1) * i := by sorry

alias «GlobalTheory».«PolUnitary».«tri_add'» := P2M_GlobalTheory_PolUnitary_tri_add__2b65d0c5e7e8
