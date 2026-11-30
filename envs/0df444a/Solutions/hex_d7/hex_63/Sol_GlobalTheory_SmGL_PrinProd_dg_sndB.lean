-- Prove2me | solution 1 for GlobalTheory.SmGL.PrinProd.dg_sndB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:14.743462+00:00
-- url     : https://prove2.me/submissions/73b32665-b1ea-476b-beba-2995ca2e242c

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
import Theorems.hex_4d.hex_87.Thm_GlobalTheory_SmGL_PrinProd_val_dg
import Theorems.hex_56.hex_2c.Thm_GlobalTheory_SmGL_PrinProd_eSt_inr
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_SmGL_Stages_pr_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace GlobalTheory.SmGL.PrinProd
theorem _root_.solution (q : midPar k r t) (h : (q : GL (Fin (r + t)) k) ∈ parab k (points (Fin (r + t))))
    (hs : sndB q ∈ parab k (points (Fin t))) (j : Fin t) :
    dg (⟨sndB q, hs⟩ : parab k (points (Fin t))) j =
      dg (⟨q, h⟩ : parab k (points (Fin (r + t)))) (Fin.natAdd r j) := Units.ext (by
  rw [val_dg, val_dg]
  show ((Stages.pr (eSt r t) (incl q)).2 : Matrix (Fin t) (Fin t) k) j j = _
  rw [Stages.pr_snd, eSt_inr]
  rfl)
end GlobalTheory.SmGL.PrinProd
