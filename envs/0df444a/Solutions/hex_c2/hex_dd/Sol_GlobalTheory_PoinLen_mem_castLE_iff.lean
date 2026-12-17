-- Prove2me | solution 1 for GlobalTheory.PoinLen.mem_castLE_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:27:07.245634+00:00
-- url     : https://prove2.me/submissions/4777a7b9-f42d-4cdb-949d-ed95751c5511

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_f6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PoincareNormCoordinateVectorMulLengthLeFive
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.PoinLen
theorem _root_.solution {n a : ℕ} (ha : a ≤ n) (k : Fin n) :
    k ∈ Finset.univ.map (Fin.castLEEmb ha) ↔ k.val < a := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨b, -, rfl⟩
    exact b.isLt
  · intro h
    exact ⟨⟨k, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
