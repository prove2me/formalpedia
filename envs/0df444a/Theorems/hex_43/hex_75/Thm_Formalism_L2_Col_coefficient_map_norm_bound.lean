-- Prove2me | Theorems.hex_43.hex_75.Thm_Formalism_L2_Col_coefficient_map_norm_bound
-- name    : Formalism.L2.Col.coefficient_map_norm_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:01:04.802347+00:00
-- url     : https://prove2.me/theorems/4375a70d-381e-5e5a-82ac-0a7e5ec12809
-- title:
--   Col: coefficient map norm bound
-- statement:
--   The Col construction uses the coefficient map norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientMapHeightBound.lean#L202-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientMapHeightBound.lean#L202-L227

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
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
variable (K : Type) [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)

theorem Formalism.L2.Col.coefficient_map_norm_bound (hS : FockSubNorm) (g : ι → GL (Fin n) K) (M : ι → Submodule (𝓞 K) (Fin n → K)) (v : InfinitePlace K)
    (x : VV K lam) :
    normAt (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) v (cfMap lam g x) ^ 2 ≤
      (∏ τ, gN K g v τ ^ dW (lam τ)) * normAt (tenH K lam M).b (tenH K lam M).X v x ^ 2 := by sorry
