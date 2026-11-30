-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.orbit_base_idempotent_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:57:44.204629+00:00
-- url     : https://prove2.me/submissions/addcbc5a-52b7-4bd8-be79-a06b56ba17d3

import Definitions.hex_f4.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsPretransitiveActO
import Definitions.hex_1a.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OrbitBaseIdempotentRank
import Theorems.hex_19.hex_c3.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_cj_cj_inv
import Theorems.hex_a6.hex_6d.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_weight_map_at_base
import Theorems.hex_17.hex_c9.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_et_cj
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_11.hex_91.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_rank_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q)
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution {p : (Fin D.a0 → Matrix (Fin N) (Fin N) k) × Sp k N} (hp : p ∈ F0 D) (t : Fin D.m) :
    IsIdempotentElem (et D p.1 p.2.1 t) ∧ (et D p.1 p.2.1 t).rank = typ D (cj (Classical.choose (mem_orbit_base_iff D hp))⁻¹ p.2.1) t := by
  obtain ⟨hg, hB, hχ⟩ := Classical.choose_spec (mem_orbit_base_iff D hp)
  set g := Classical.choose (mem_orbit_base_iff D hp)
  have e1 : p.1 = fun i => cj g (D.z i) := funext hg
  have e2 : p.2.1 = cj g (cj g⁻¹ p.2.1) := (cj_cj_inv g _).symm
  have e3 : et D p.1 p.2.1 t = cj g (∑ j, D.κ t j • pe (D.a j) (cj g⁻¹ p.2.1)) := by
    conv_lhs => rw [e1, e2]
    rw [et_cj, et, weight_map_at_base]
  rw [e3]
  refine ⟨?_, rank_conj g _⟩
  show cj g _ * cj g _ = cj g _
  rw [← cj_mulM, ((D.spec _ hB hχ).2.2.2.2.2.2.2.2.1 t).eq]
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
