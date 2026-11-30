-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.trace_eq_nextCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:33:30.962452+00:00
-- url     : https://prove2.me/submissions/ee467e8b-9164-453b-8345-db4039fe5bd4

import Mathlib
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_fd.hex_ba.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKLink

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.GLq
open scoped IntermediateField
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {g n : ℕ} [Fact g.Prime] (hn : 0 < n) (y : Mt g n) :
    Matrix.trace y = -(LinearMap.charpoly (Matrix.toLin' y)).nextCoeff := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.charpoly_toLin', Matrix.trace_eq_neg_charpoly_coeff, nextCoeff_of_natDegree_pos,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hn
end DiscreteGroups.sglob.DzType.Kon
