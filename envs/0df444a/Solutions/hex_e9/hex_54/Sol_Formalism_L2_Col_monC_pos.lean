-- Prove2me | solution 1 for Formalism.L2.Col.monC_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:43.724155+00:00
-- url     : https://prove2.me/submissions/1f8e8ba9-b630-4315-a1cc-102759c617cc

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd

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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {κ : ℕ} (lam : ι → DomWeight (κ + 1)) : 0 < monC lam := by
  unfold monC
  have : ∀ τ, (0 : ℝ) < (((lam τ).natW 0 : ℝ) + κ + 1) ^ ((κ + 1) * κ / 2) := fun τ => by positivity
  have h2 := Finset.prod_pos fun τ (_ : τ ∈ Finset.univ) => this τ
  positivity
end Formalism.L2.Col
