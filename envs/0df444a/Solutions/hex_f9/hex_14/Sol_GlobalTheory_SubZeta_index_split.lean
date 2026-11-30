-- Prove2me | solution 1 for GlobalTheory.SubZeta.index_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:07.540466+00:00
-- url     : https://prove2.me/submissions/608b99e9-1e0c-4514-a736-216ce987f145

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
import Theorems.hex_f1.hex_13.Thm_GlobalTheory_SubZeta_index_eq_mul_of_exact
import Theorems.hex_c4.hex_52.Thm_GlobalTheory_SubZeta_headL_apply
import Theorems.hex_fe.hex_0d.Thm_GlobalTheory_SubZeta_consL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.SubZeta
theorem _root_.solution {r : ℕ} (M : Submodule O (Fin (r+1) → O)) :
    M.toAddSubgroup.index =
      (M.map (headL r)).toAddSubgroup.index * (M.comap (consL r)).toAddSubgroup.index := by
  have hπ : Function.Surjective (headL (O := O) r).toAddMonoidHom :=
    fun a => ⟨Fin.cons a 0, by simp [headL_apply]⟩
  have hι : (consL (O := O) r).toAddMonoidHom.range = (headL (O := O) r).toAddMonoidHom.ker := by
    ext x
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe,
      headL_apply, consL_apply]
    constructor
    · rintro ⟨y, rfl⟩
      simp
    · intro h
      exact ⟨Fin.tail x, by rw [← h]; exact Fin.cons_self_tail x⟩
  have := index_eq_mul_of_exact _ hπ _ hι M.toAddSubgroup
  rw [this]
  congr 2
  all_goals (ext x; simp)
end GlobalTheory.SubZeta
