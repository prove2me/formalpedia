-- Prove2me | solution 1 for NUS.CompressionState.projectedRow_live
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:46:11.048336+00:00
-- url     : https://prove2.me/submissions/dbb9fdef-9fe1-405b-8a7f-13d0494f8dbd

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_65.hex_05.Thm_NUS_count_pair_apply
import Theorems.hex_2c.hex_3a.Thm_NUS_liveLabels_source_pair
import Theorems.hex_5d.hex_9d.Thm_NUS_CompressionState_live_coord_uvec

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.CompressionState
theorem _root_.solution (st : CompressionState S P C V) {i j : V}
    (_hij : i ≠ j) {t : Sym2 (Fin n)}
    (ht : t ∈ MinimalNUS.rectangle (st.blocks.block i) (st.blocks.block j)) :
    (fun v => st.projectedRow t (Sum.inr v)) =
      departingLive i j (liveLabels st.blocks (P.μ t)) := by
  have hsrc := liveLabels_source_pair st.blocks ht
  ext v
  change st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inr v) = _
  rw [show Submodule.Quotient.mk (S.rho P t) =
      Submodule.Quotient.mk (uvec t) - Submodule.Quotient.mk (uvec (P.μ t)) by
        rw [MinimalNUS.rho, Submodule.Quotient.mk_sub]]
  rw [map_sub, Finsupp.sub_apply, st.live_coord_uvec, st.live_coord_uvec]
  rw [hsrc, count_pair_apply]
  rfl
end NUS.CompressionState
