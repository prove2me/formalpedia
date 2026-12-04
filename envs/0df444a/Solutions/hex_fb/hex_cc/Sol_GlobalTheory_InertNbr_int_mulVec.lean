-- Prove2me | solution 1 for GlobalTheory.InertNbr.int_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:28.359627+00:00
-- url     : https://prove2.me/submissions/c9f8917a-14b0-4650-8651-0f5cf17c2f2b

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.InertNbr
theorem _root_.solution (S : Subring R) {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j, M i j ∈ S) {z : Fin n → R}
    (hz : ∀ i, z i ∈ S) (i : Fin n) : (M *ᵥ z) i ∈ S :=
  S.sum_mem (t := Finset.univ) fun j _ => mul_mem (hM i j) (hz j)
end GlobalTheory.InertNbr
