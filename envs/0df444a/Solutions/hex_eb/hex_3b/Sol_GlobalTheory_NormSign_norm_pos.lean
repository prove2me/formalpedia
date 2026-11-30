-- Prove2me | solution 1 for GlobalTheory.NormSign.norm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:52.330548+00:00
-- url     : https://prove2.me/submissions/9ff23777-5034-4645-9cf3-f0048e2b7214

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
import Theorems.hex_64.hex_af.Thm_GlobalTheory_NormSign_prod_embT
import Theorems.hex_a9.hex_44.Thm_GlobalTheory_NormSign_part_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign
namespace GlobalTheory.NormSign
theorem _root_.solution : ∀ (D : D7) (t : 𝓞 D.host.E) (B : Ideal (𝓞 D.host.E)), t ≠ 0 → D.host.conj (t : D.host.E) = t →
    Ideal.span {t} = B * (D.host.conj • B) → 0 < (∏ τ, embT D τ (t : D.host.E)).re := by
  intro D t B h0 ht hB
  rw [prod_embT]
  exact part_pos D.host t B h0 ht hB
end GlobalTheory.NormSign
