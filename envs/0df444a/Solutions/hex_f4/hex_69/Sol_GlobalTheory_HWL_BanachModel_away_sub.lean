-- Prove2me | solution 1 for GlobalTheory.HWL.BanachModel.away_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:38:02.838483+00:00
-- url     : https://prove2.me/submissions/9b922de8-6346-4a8f-8916-74f621f8aeaa

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGaloisStatement
import Definitions.hex_95.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcris

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachModel
namespace GlobalTheory.HWL.BanachModel
theorem _root_.solution {p : ℕ} {Z L : Type} [CommRing Z] [Field L] [Algebra Z L] (O : Subalgebra Z L)
    (h0 : (p : L) ≠ 0) (h : ∀ x : L, ∃ m : ℕ, x * (p : L) ^ m ∈ O) :
    IsLocalization.Away ((p : ℕ) : ↥O) L := by
  refine IsLocalization.Away.mk _ ?_ (fun x => ?_) (fun a b h => ⟨0, ?_⟩)
  · rw [map_natCast]
    exact h0.isUnit
  · obtain ⟨m, hx⟩ := h x
    exact ⟨m, ⟨_, hx⟩, by rw [map_natCast]; rfl⟩
  · rw [Subtype.val_injective h]
end GlobalTheory.HWL.BanachModel
