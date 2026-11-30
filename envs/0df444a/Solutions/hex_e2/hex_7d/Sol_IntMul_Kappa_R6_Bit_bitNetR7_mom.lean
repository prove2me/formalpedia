-- Prove2me | solution 1 for IntMul.Kappa.R6.Bit.bitNetR7_mom
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:38:39.923139+00:00
-- url     : https://prove2.me/submissions/478f3533-7eaa-4be2-9415-43bb5d9b02f9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_cd.hex_9d.Thm_IntMul_Kappa_DeferredReadout_Staircase_auxiliaryReadouts
import Theorems.hex_a6.hex_1b.Thm_IntMul_Kappa_R6_Bit_staircaseBitProgram_of_auxiliaryReadouts
import Theorems.hex_ff.hex_20.Thm_IntMul_Kappa_R6_Bit_NB_good_mats
import Theorems.hex_43.hex_92.Thm_IntMul_Kappa_R6_Bit_BitNetMomStmtG_of_eq

open IntMul.Kappa IntMul.Kappa.R6.Bit

theorem solution : BitNetMomStmtG 108516254 529 IntMul.Kappa.Jain.bitR7 := by
  classical
  obtain ⟨T, q₀, C, runs, rational, formal, moments⟩ :=
    IntMul.Kappa.R6.Bit.staircaseBitProgram_of_auxiliaryReadouts IntMul.Kappa.DeferredReadout.Staircase.auxiliaryReadouts
  let factors : Finset (QMat2 529) :=
    (C.edges.flatMap fun e => [e.E₁, e.E₂]).toFinset
  obtain ⟨qE, good⟩ := NB.good_mats factors
  apply BitNetMomStmtG_of_eq 108516254 529 T (max q₀ qE) IntMul.Kappa.Jain.bitR7 C runs ?_ moments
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
