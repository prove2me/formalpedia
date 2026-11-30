-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.exists_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:13.070906+00:00
-- url     : https://prove2.me/submissions/ea023452-0939-480c-82b7-a9b425594509

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_a1.hex_df.Thm_GlobalTheory_GoodCharsCompare_g_pow_sub_pos
import Theorems.hex_14.hex_a0.Thm_GlobalTheory_GoodCharsCompare_exists_prim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 0 < Fintype.card ι) {y : Fbar g}
    (hy : y ^ (g ^ Fintype.card ι - 1) = 1) :
    ∃ M : Matrix ι ι (ZMod g), minpoly (ZMod g) M = minpoly (ZMod g) y := by
  haveI : NeZero (g ^ Fintype.card ι - 1) := ⟨(g_pow_sub_pos hd).ne'⟩
  obtain ⟨φ, u, hu⟩ := exists_prim (g := g) hd
  obtain ⟨m, -, hm⟩ := hu.eq_pow_of_pow_eq_one hy
  let B : Module.Basis ι (ZMod g) (GaloisField g (Fintype.card ι)) :=
    (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank g hd.ne')).reindex (Fintype.equivFin ι).symm
  refine ⟨Algebra.leftMulMatrix B (u ^ m), ?_⟩
  rw [minpoly.algHom_eq _ (Algebra.leftMulMatrix_injective B), ← hm, ← map_pow, minpoly.algHom_eq _ φ.injective]
end GlobalTheory.GoodCharsCompare
