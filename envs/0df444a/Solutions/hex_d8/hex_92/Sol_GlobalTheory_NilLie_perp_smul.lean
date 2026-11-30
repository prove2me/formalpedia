-- Prove2me | solution 1 for GlobalTheory.NilLie.perp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:49.123097+00:00
-- url     : https://prove2.me/submissions/512791e6-4406-4440-ae21-abab9b850745

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_17.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsInStabilizerNilradicalLieTripleMulEqZero
import Theorems.hex_26.hex_1e.Thm_GlobalTheory_CoverRadiiEq_hform_eq_dot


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
theorem _root_.solution (c : K) {u : Fin n → K} (h : u ∈ perpSet s J W) :
    c • u ∈ perpSet s J W := fun w hw => by
  have h1 := h w hw
  rw [GlobalTheory.CoverRadiiEq.hform_eq_dot] at *
  rw [mulVec_smul, dotProduct_smul, h1, smul_zero]
end GlobalTheory.NilLie
