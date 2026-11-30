-- Prove2me | solution 1 for GlobalTheory.LvT.ValEq.blk_round_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:50:30.072138+00:00
-- url     : https://prove2.me/submissions/f32af572-b2c2-4606-b765-0a900164ad09

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
import Theorems.hex_f2.hex_dd.Thm_GlobalTheory_LvT_ValEq_blk_round_ten
import Theorems.hex_1a.hex_6c.Thm_GlobalTheory_LvT_ValEq_blk_basis
import Theorems.hex_74.hex_95.Thm_Formalism_BasicNotions_factSqActMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P
namespace GlobalTheory.LvT.ValEq
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (l : ι → DomWeight n) (g k : ι → GL (Fin n) ℂ)
    (z : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    blk (fun τ => roundAct ℂ n (l τ) (g τ * k τ)) z =
      blk (fun τ => roundAct ℂ n (l τ) (g τ)) (blk (fun τ => roundAct ℂ n (l τ) (k τ)) z) := by
  have : blk (fun τ => roundAct ℂ n (l τ) (g τ * k τ)) =
      blk (fun τ => roundAct ℂ n (l τ) (g τ)) ∘ₗ blk (fun τ => roundAct ℂ n (l τ) (k τ)) := by
    apply (MvPolynomial.basisMonomials (ι × Fin n × Fin n) ℂ).ext
    intro mon
    rw [LinearMap.comp_apply, blk_basis, blk_basis, blk_round_ten]
    exact congrArg ten (funext fun τ => (factSqActMul ℂ n (l τ) _ _ _).2)
  rw [this]; rfl
end GlobalTheory.LvT.ValEq
