-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.exists_orb_homeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:49:19.534528+00:00
-- url     : https://prove2.me/submissions/d0f357b4-d675-4e11-9eb7-2edca6ce8755

import Definitions.hex_37.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransferAlt
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Definitions.hex_24.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Pieces
import Definitions.hex_f4.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsPretransitiveActO
import Theorems.hex_9f.hex_98.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_mem_GzS_iff
import Theorems.hex_9b.hex_ae.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_self_mem_orb
import Theorems.hex_f0.hex_d6.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_isClosed_orb
import Theorems.hex_a0.hex_64.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_continuousSMul_actO
import Theorems.hex_27.hex_ed.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_isPretransitive_actO
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8b.hex_d7.Thm_PositivityTheory_RgUd_T_Desc_SLF_exists_quotient_homeo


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
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution (hO : OrbClosed k) {r : ℕ} {S : Subalgebra k (Matrix (Fin N) (Fin N) k)} (hS : CR S)
    {b : Fin r → Matrix (Fin N) (Fin N) k} (hb : S.toSubmodule = Submodule.span k (Set.range b)) :
    ∃ e : GL (Fin N) k ⧸ GzS S ≃ₜ Orb b, ∀ g : GL (Fin N) k, ((e g : Orb b) : Fin r → Matrix (Fin N) (Fin N) k) =
      fun i => cj g (b i) := by
  letI := actO b
  haveI := continuousSMul_actO b
  haveI := isPretransitive_actO b
  haveI : LocallyCompactSpace (Orb b) := (isClosed_orb hO hS hb).locallyCompactSpace
  obtain ⟨e, he⟩ := exists_quotient_homeo (G := GL (Fin N) k) (⟨b, self_mem_orb b⟩ : Orb b)
  have hst : MulAction.stabilizer (GL (Fin N) k) (⟨b, self_mem_orb b⟩ : Orb b) = GzS S := by
    ext g
    rw [MulAction.mem_stabilizer_iff, mem_GzS_iff hb]
    constructor
    · intro h i
      exact congrFun (congrArg Subtype.val h) i
    · intro h
      exact Subtype.ext (funext h)
  have key : ∀ H : Subgroup (GL (Fin N) k),
      MulAction.stabilizer (GL (Fin N) k) (⟨b, self_mem_orb b⟩ : Orb b) = H →
      ∃ e : GL (Fin N) k ⧸ H ≃ₜ Orb b, ∀ g : GL (Fin N) k,
        ((e g : Orb b) : Fin r → Matrix (Fin N) (Fin N) k) = fun i => cj g (b i) := by
    rintro H rfl
    exact ⟨e, fun g => by rw [he g]; rfl⟩
  exact key _ hst
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
