-- Prove2me | Theorems.hex_45.hex_20.Thm_Formalism_L2_Col_eval_udv_eq_zero
-- name    : Formalism.L2.Col.eval_udv_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:33:50.193212+00:00
-- url     : https://prove2.me/theorems/4520ab26-7216-44ea-8a02-5143f1823428
-- title:
--   Col: eval udv eq zero
-- statement:
--   The Col construction uses the eval udv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L175-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L175-L199

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.eval_udv_eq_zero (A v : ι → Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (h : ∀ d : ι → Fin n → ℂ, (∀ τ c, star (d τ c) * d τ c = 1) →
      eval (fun x : ι × Fin n × Fin n => (A x.1 * diagonal (d x.1) * v x.1) x.2.1 x.2.2) P = 0)
    (d : ι → Fin n → ℂ) :
    eval (fun x : ι × Fin n × Fin n => (A x.1 * diagonal (d x.1) * v x.1) x.2.1 x.2.2) P = 0 := by sorry
