-- Prove2me | Theorems.hex_32.hex_93.Thm_GlobalTheory_HopfQuot_ideal_eq_of_le_of_finrank_eq
-- name    : GlobalTheory.HopfQuot.ideal_eq_of_le_of_finrank_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:36:16.072263+00:00
-- url     : https://prove2.me/theorems/329341c3-bc02-55a4-a6da-e4a12f736d91
-- title:
--   Hopf Quot: ideal eq of le of finrank eq
-- statement:
--   The Hopf Quot construction uses the ideal eq of le of finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientFiniteCommGroupSchemeClosedSubgrou.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientFiniteCommGroupSchemeClosedSubgrou.lean#L110-L119

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_af.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHopfAlgebraEqRangeMulKernelStatement
import Definitions.hex_b6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFrobeniusPullbackCotangentModVersc
import Definitions.hex_a4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientFiniteCommGroupSchemeClosedSubgrou
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
noncomputable section
open GlobalTheory GlobalTheory.HopfQuot
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A] [IsCocomm k A]
  [Module.Finite k A] {C : Type} [CommRing C] [HopfAlgebra k C] [IsCocomm k C] [Module.Finite k C]
  (π : A →ₐc[k] C)

theorem GlobalTheory.HopfQuot.ideal_eq_of_le_of_finrank_eq {R : Type} [CommRing R] [Algebra k R] [Module.Finite k R]
    {I J : Ideal R} (hIJ : I ≤ J)
    (h : Module.finrank k (R ⧸ I) = Module.finrank k (R ⧸ J)) : I = J := by sorry
