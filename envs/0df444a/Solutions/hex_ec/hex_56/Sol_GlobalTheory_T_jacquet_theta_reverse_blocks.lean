-- Prove2me | solution 1 for GlobalTheory.T.jacquet_theta_reverse_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:53:13.743025+00:00
-- url     : https://prove2.me/submissions/0c480583-0da8-4551-9c27-209747e1d729

import Mathlib
import Definitions.hex_8e.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetThetaReverseBlocks
import Mathlib
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_09.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetThetaReverseBlocksStatement
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e3.hex_d9.Thm_GlobalTheory_CompanionTheory_JacTheta_nonempty_jac_comp_thetaW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL Zc.Cos GlobalTheory.CompanionTheory.ThetaProd
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (hd' : ∑ a, d (Fin.rev a) = N)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
    Nonempty ((jac (stdBlocks d hd) (π.comp (thetaW k N))).Equiv
      ((jac (stdBlocks (fun a => d (Fin.rev a)) hd') π).comp (thetaL d))) := by
  first | exact @GlobalTheory.CompanionTheory.JacTheta.nonempty_jac_comp_thetaW | (intros; apply GlobalTheory.CompanionTheory.JacTheta.nonempty_jac_comp_thetaW <;> all_goals assumption)
