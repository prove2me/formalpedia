-- Prove2me | solution 1 for GlobalTheory.NilLie.nil_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:35.317794+00:00
-- url     : https://prove2.me/submissions/ef74d144-8d9a-42e5-b976-42d5e9017b3c

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_17.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsInStabilizerNilradicalLieTripleMulEqZero
import Theorems.hex_68.hex_a1.Thm_GlobalTheory_NilLie_perp_add
import Theorems.hex_37.hex_f5.Thm_GlobalTheory_NilLie_cT_add
import Theorems.hex_ea.hex_5d.Thm_GlobalTheory_NilLie_skew_eq
import Theorems.hex_5d.hex_4f.Thm_GlobalTheory_CoverRadiiEq_skew_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLie
open GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {s : K →+* K} {J : Matrix (Fin n) (Fin n) K}
  {W : Submodule K (Fin n → K)}
namespace GlobalTheory.NilLie
theorem _root_.solution {Y Y' : Matrix (Fin n) (Fin n) K} (h : InNil s J W Y) (h' : InNil s J W Y') :
    InNil s J W (Y + Y') := by
  refine ⟨(GlobalTheory.CoverRadiiEq.skew_iff s J _).1 ?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [cT_add, add_mul, skew_eq h, skew_eq h', mul_add]; abel
  · rw [add_mulVec]; exact perp_add (h.2.1 u) (h'.2.1 u)
  · rw [add_mulVec]; exact W.add_mem (h.2.2.1 u hu) (h'.2.2.1 u hu)
  · rw [add_mulVec, h.2.2.2 u hu, h'.2.2.2 u hu, add_zero]
end GlobalTheory.NilLie
