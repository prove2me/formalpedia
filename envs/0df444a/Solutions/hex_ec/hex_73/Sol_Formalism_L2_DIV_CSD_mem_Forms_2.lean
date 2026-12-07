-- Prove2me | solution 2 for Formalism.L2.DIV.CSD.mem_Forms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:50.654223+00:00
-- url     : https://prove2.me/submissions/04af4760-363f-4950-91b1-68140d9649b7

import Definitions.hex_06.hex_af.Def_Formalism_LocalToGlobal_Divisibility_ClassSum
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.CSD
open Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
theorem solution (f : S.Cl → S.V) : f ∈ S.Forms ↔ ∀ c (γ : S.Gam c), S.ρ c γ (f c) = f c := by 
  exact Iff.rfl
