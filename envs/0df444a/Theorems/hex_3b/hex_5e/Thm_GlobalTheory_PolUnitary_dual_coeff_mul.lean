-- Prove2me | Theorems.hex_3b.hex_5e.Thm_GlobalTheory_PolUnitary_dual_coeff_mul
-- name    : GlobalTheory.PolUnitary.dual_coeff_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:37:53.923298+00:00
-- url     : https://prove2.me/theorems/3b5eaff8-18f5-59e1-8caa-cf52cde11196
-- title:
--   Pol Unitary: dual coeff mul
-- statement:
--   The Pol Unitary construction uses the dual coeff mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPolynomialCoefficientsEq.lean#L32-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPolynomialCoefficientsEq.lean#L32-L59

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

theorem GlobalTheory.PolUnitary.dual_coeff_mul {q : ℂ} (hq : q ≠ 0) {r : ℕ} {f : ℂ[X]} (hf : f ≠ 0) (hd : f.natDegree = r) {k : ℕ} (hk : k ≤ r) :
    (dualPoly (q ^ (r - 1)) f).coeff k / ((-1) ^ k * q ^ (k * (k - 1) / 2)) *
        (f.coeff r / ((-1) ^ r * q ^ (r * (r - 1) / 2))) =
      f.coeff (r - k) / ((-1) ^ (r - k) * q ^ ((r - k) * (r - k - 1) / 2)) := by sorry
