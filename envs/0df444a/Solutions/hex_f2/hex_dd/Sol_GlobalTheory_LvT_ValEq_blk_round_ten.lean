-- Prove2me | solution 1 for GlobalTheory.LvT.ValEq.blk_round_ten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:10:21.87704+00:00
-- url     : https://prove2.me/submissions/2cf50cf6-55f7-4561-9907-a0983c7f6a44

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
import Theorems.hex_b2.hex_52.Thm_Formalism_MainNotions_product_first_zeroth_parts_blk_ten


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
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (l : ι → DomWeight n) (g : ι → GL (Fin n) ℂ)
    (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    blk (fun τ => roundAct ℂ n (l τ) (g τ)) (ten f) = ten fun τ => roundAct ℂ n (l τ) (g τ) (f τ) :=
  Formalism.MainNotions.product_first_zeroth_parts.blk_ten (fun τ => roundL (l τ) (g τ)) f
end GlobalTheory.LvT.ValEq
