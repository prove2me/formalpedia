-- Prove2me | solution 1 for IntMul.Kappa.R8.bitNetR7plain_mom
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:22:18.819824+00:00
-- url     : https://prove2.me/submissions/7786232f-7851-4ceb-8fc6-2cdb1cc4f3a4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_78.hex_2a.Thm_IntMul_Kappa_DeferredReadout_Plain_nesting
import Theorems.hex_91.hex_b6.Thm_IntMul_Kappa_R8_plainBitProgram_of_readoutNesting
import Theorems.hex_ff.hex_20.Thm_IntMul_Kappa_R6_Bit_NB_good_mats
import Theorems.hex_43.hex_92.Thm_IntMul_Kappa_R6_Bit_BitNetMomStmtG_of_eq

open IntMul.Kappa IntMul.Kappa.R6.Bit

theorem solution : BitNetMomStmtG 104719230 529 IntMul.Kappa.Jain.bitR7plain := by
  classical
  obtain ⟨T, q₀, C, runs, rational, formal, moments⟩ :=
    IntMul.Kappa.R8.plainBitProgram_of_readoutNesting IntMul.Kappa.DeferredReadout.Plain.nesting
  let factors : Finset (QMat2 529) :=
    (C.edges.flatMap fun e => [e.E₁, e.E₂]).toFinset
  obtain ⟨qE, good⟩ := NB.good_mats factors
  apply BitNetMomStmtG_of_eq 104719230 529 T (max q₀ qE) IntMul.Kappa.Jain.bitR7plain C runs ?_ moments
  intro q hq hbig f
  have hE : qE < q := (le_max_right _ _).trans_lt hbig
  have hF : q₀ < q := (le_max_left _ _).trans_lt hbig
  refine ⟨?_, formal q hq hF f⟩
  intro e he
  obtain ⟨triangle, diagonal⟩ := rational e he
  have first : e.E₁ ∈ factors := by
    dsimp only [factors]
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
  have second : e.E₂ ∈ factors := by
    dsimp only [factors]
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
  exact ⟨fun i j hij => (triangle i j hij).1, fun i j hij => (triangle i j hij).2,
    fun i => (good q hq hE f e.E₁ first i i).2 (diagonal i).1,
    fun i => (good q hq hE f e.E₂ second i i).2 (diagonal i).2⟩
