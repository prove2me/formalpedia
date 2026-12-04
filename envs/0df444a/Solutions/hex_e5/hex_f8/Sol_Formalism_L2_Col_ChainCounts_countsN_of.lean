-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.countsN_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:04:20.880614+00:00
-- url     : https://prove2.me/submissions/814d33fa-9695-4f15-b70d-20f01cdcf64c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_88.hex_c8.Thm_Formalism_L2_Col_ChainCounts_gg_pos
import Theorems.hex_91.hex_d5.Thm_Formalism_L2_Col_ChainCounts_dimY_le
import Theorems.hex_7c.hex_4c.Thm_Formalism_L2_Col_ChainCounts_N_le
import Theorems.hex_79.hex_0f.Thm_Formalism_L2_Col_ChainCounts_card_beta_le
import Theorems.hex_59.hex_80.Thm_Formalism_L2_Col_ChainCounts_ybSet_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {Ch : Chars X Pr R.m} {G : ChGlob X R.m} {m2 : ℕ} (hL : ChIdx.Ok Ch sel mu cst L G m2) (hPr : Pr.Ok)
    (hU : UnifG Pr) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) : CountsN sel mu cst L m2 where
  n0 := Fintype.card_eq_one_iff.2 hL.zero_uniq
  nLast := Fintype.card_eq_one_iff.2 hL.last_uniq
  nMid j hj1 hj2 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine (card_beta_le sel mu cst L hL hPr hU hQ (by omega : i < m2)).trans ?_
    have hD := dimY_le R (j := i + 1) (by rw [hL.hm]; omega)
    refine Nat.pow_le_pow_right (gg_pos hPr) (Nat.mul_le_mul_left _ ?_)
    rw [sq]
    exact Nat.mul_le_mul hD hD
  ybFin u p := (ybSet_count sel mu cst hPr hU hQ p.deco).1
  nY u p := by
    refine (ybSet_count sel mu cst hPr hU hQ p.deco).2.trans ?_
    exact Nat.pow_le_pow_right (gg_pos hPr) (Nat.mul_le_mul_left _ (N_le R (by rw [hL.hm]; omega)))
end Formalism.L2.Col.ChainCounts
