-- Prove2me | solution 2 for Formalism.L2.Col.cfMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:24.823482+00:00
-- url     : https://prove2.me/submissions/fba411e4-8da7-485d-9a9b-526daad513f0

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {K : Type} [Field K]
theorem solution (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) (x : VV K lam) (m : MonI lam) :
    cfMap lam g x m = coeff m.1 (trAct g x.1) := by 
  rfl
