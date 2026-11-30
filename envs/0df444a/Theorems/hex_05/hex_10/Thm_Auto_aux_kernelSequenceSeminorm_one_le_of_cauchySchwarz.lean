-- Prove2me | Theorems.hex_05.hex_10.Thm_Auto_aux_kernelSequenceSeminorm_one_le_of_cauchySchwarz
-- name    : Auto.aux_kernelSequenceSeminorm_one_le_of_cauchySchwarz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:29.908375+00:00
-- url     : https://prove2.me/theorems/05107246-da97-49cc-accd-544ef9cf91b8
-- title:
--   Auto: aux kernel Sequence Seminorm one le of cauchy Schwarz
-- statement:
--   A one-coordinate seminorm descends through a fixed Cauchy--Schwarz bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L4971-L5032
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L4971-L5032

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_kernelSequenceSeminorm_one_le_of_cauchySchwarz {n : ℕ} (hn : 2 < n)
    (L : KernelSequence 1) (T : KernelSequence 2)
    {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hT : kernelSequenceSeminorm n 2 (by omega) (by omega) T ≤ ENNReal.ofReal U)
    (hpoint : ∀ (J : {J : ℕ // 0 < J}) (F : NormalizedFunctionTuple n),
      |prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, L (j : ℤ) y)
        (fun r => F.1 r)| ≤
      Real.sqrt |prismForm n 2 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, T (j : ℤ) y)
        (fun r => F.1 r)| * Real.sqrt (C * (J.1 : ℝ))) :
    kernelSequenceSeminorm n 1 (by omega) (by omega) L ≤
      ENNReal.ofReal (Real.sqrt C * Real.sqrt U) := by sorry
