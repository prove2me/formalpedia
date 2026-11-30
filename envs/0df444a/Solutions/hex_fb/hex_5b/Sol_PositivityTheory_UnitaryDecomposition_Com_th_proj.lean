-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.th_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:43:54.944331+00:00
-- url     : https://prove2.me/submissions/15e5b77a-f9e6-432c-911b-d022862c2e92

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_bf.hex_c8.Thm_PositivityTheory_UnitaryDecomposition_Com_th_mul
import Theorems.hex_5e.hex_a3.Thm_PositivityTheory_UnitaryDecomposition_Com_th_eig
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V}
  {m : Fin (N + 1) → ℂ}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (hE : GlRel E) (hq : ∀ u v, qdet E u v = (∏ j, (u + m j)) • v) {ι : Type} (S : Finset ι)
    (Y : ι → Fin (N + 1) → V) (κ : ι → ℂ) (hκ : Set.InjOn κ S) (hY : ∀ t ∈ S, EE E (Y t) = κ t • Y t) {s : ι} (hs : s ∈ S)
    (i : Fin (N + 1)) (hi : κ s = N + m i) :
    Th E (-m i) (∑ t ∈ S, Y t) = (∏ j ∈ univ.erase i, (-m i + m j)) • Y s := by
  rw [map_sum, Finset.sum_eq_single_of_mem s hs fun t ht hts => ?_]
  · exact th_eig hE hq i (hi ▸ hY s hs) _
  · have h := th_mul hE hq (hY t ht) (-m i)
    rw [Finset.prod_eq_zero (mem_univ i) (by ring), zero_smul, smul_eq_zero] at h
    refine h.resolve_left fun h0 => hts (hκ ht hs ?_)
    rw [hi]; linear_combination h0
end PositivityTheory.UnitaryDecomposition.Com
