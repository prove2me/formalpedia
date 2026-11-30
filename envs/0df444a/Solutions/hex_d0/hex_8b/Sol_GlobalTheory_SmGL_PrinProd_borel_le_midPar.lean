-- Prove2me | solution 1 for GlobalTheory.SmGL.PrinProd.borel_le_midPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:50:45.609135+00:00
-- url     : https://prove2.me/submissions/3957c2dd-4e11-42a3-a381-fec722abcefe

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
import Theorems.hex_85.hex_e9.Thm_GlobalTheory_SmGL_PrinProd_eSt_inl
import Theorems.hex_86.hex_50.Thm_GlobalTheory_SmGL_PrinProd_mem_parab_of_borel
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_SmGL_Stages_pr_fst
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_SmGL_mem_borel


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
theorem _root_.solution : parab k (points (Fin (r + t))) ≤ midPar k r t := fun g hg =>
  (mem_midPar r t ⟨g, mem_parab_of_borel hg⟩).2 ((mem_borel _).2 fun i j hij => by
    show ((Stages.pr (eSt r t) ⟨g, mem_parab_of_borel hg⟩).1 : Matrix (Fin r) (Fin r) k) i j = 0
    rw [Stages.pr_fst, eSt_inl, eSt_inl]
    exact (mem_borel _).1 hg _ _ (by rw [Fin.lt_def, Fin.coe_castAdd, Fin.coe_castAdd]; exact hij))
end GlobalTheory.SmGL.PrinProd
