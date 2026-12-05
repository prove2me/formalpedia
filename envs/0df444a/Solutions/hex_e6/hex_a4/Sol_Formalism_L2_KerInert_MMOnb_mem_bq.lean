-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.mem_bq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:20.97381+00:00
-- url     : https://prove2.me/submissions/52b54f90-178b-4594-b119-fd12b7591b95

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_11.hex_3c.Thm_Formalism_L2_KerInert_MMOnb_plc_mem
import Theorems.hex_f2.hex_56.Thm_Formalism_L2_KerInert_MMOnb_smul_bq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
theorem solution {m : ℕ} (p : ℕ) (e : Fin m → Matrix (Fin 1) (Fin 1) D.host.E) (n : Fin m → ℕ)
    (Q : Fin m → Matrix (Fin 4) (Fin 4) ℤ) (hn0 : ∀ i, n i ≠ 0) (hncop : ∀ i, Nat.Coprime (n i) p)
    (he : ∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) • e i ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1))
    (ik : Fin m × Fin 4) :
    ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) • bq e n Q ik ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) := by
  obtain ⟨s, hs, hmem⟩ := he ik.1
  refine ⟨n ik.1 * s, Nat.Coprime.mul (hncop ik.1) hs, ?_⟩
  rw [smul_bq e n Q hn0 ik s]
  exact Submodule.sum_mem _ (fun j _ => zsmul_mem (plc_mem j hmem) _)
