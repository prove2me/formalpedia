-- Prove2me | solution 1 for P2M_GlobalTheory_WedgeDen_exists_smul__Multi_eq_smul__Multi_774404930d12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:00:40.609528+00:00
-- url     : https://prove2.me/submissions/d196f3a1-ac90-4833-9d9d-6ff472ab9563

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_ff.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingMapLinearCombination
import Definitions.hex_cc.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorWedgeEqOfLocalizedSpan
import Theorems.hex_44.hex_a7.Thm_P2M_GlobalTheory_WedgeDen_alternatingMap_sum_smul_eq_det_smul__82313561ff79

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.WedgeDen
namespace GlobalTheory.WedgeDen
theorem _root_.solution : ∀ (R L M : Type) [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module L M] (S : Submonoid R) (n : ℕ) (g w : Fin n → M), (∀ i, ∃ r ∈ S, ∃ c : Fin n → R, algebraMap R L r • w i = ∑ l, algebraMap R L (c l) • g l) → ∃ r ∈ S, ∃ c : R, algebraMap R L r • ExteriorAlgebra.ιMulti L n w = algebraMap R L c • ExteriorAlgebra.ιMulti L n g := by
  intro R L M _ _ _ _ _ S n g w h
  classical
  choose r hr c hc using h
  refine ⟨∏ i, r i, prod_mem fun i _ => hr i, (Matrix.of c).det, ?_⟩
  rw [map_prod, ← AlternatingMap.map_smul_univ]
  simp_rw [hc]
  rw [alternatingMap_sum_smul_eq_det_smul', RingHom.map_det]
  rfl
end GlobalTheory.WedgeDen
