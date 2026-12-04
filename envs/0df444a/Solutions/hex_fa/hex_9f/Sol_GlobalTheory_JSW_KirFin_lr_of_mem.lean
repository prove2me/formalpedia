-- Prove2me | solution 1 for GlobalTheory.JSW.KirFin.lr_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:31:18.953882+00:00
-- url     : https://prove2.me/submissions/6903c96d-fff9-42ae-b7cb-95de6cc1562d

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Theorems.hex_01.hex_80.Thm_GlobalTheory_JSW_KirFin_lr_eq_iff
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin
variable {F : Type} [NormedField F]
variable {m : ℕ}
namespace GlobalTheory.JSW.KirFin
theorem _root_.solution {u : GL (Fin (m + 1)) F} (hu : u ∈ unipB F (Fin (m + 1))) : lr u = lr 1 := by
  rw [mem_unipB] at hu
  refine lr_eq_iff.2 fun j => ?_
  split_ifs with h
  · rw [h]; exact hu.2 _
  · exact hu.1 _ _ (Fin.lt_last_iff_ne_last.2 h)
end GlobalTheory.JSW.KirFin
