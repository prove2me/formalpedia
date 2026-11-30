-- Prove2me | Theorems.hex_37.hex_d5.Thm_Auto_aux_inductPositiveTerms_kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
-- name    : Auto.aux_inductPositiveTerms.kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:29:51.736817+00:00
-- url     : https://prove2.me/theorems/37d528c1-f3a9-508a-858b-85a2c2da2395
-- title:
--   aux induct Positive Terms: kernel Sequence Seminorm tensor Square Extension le of base majorant
-- statement:
--   The aux induct Positive Terms construction uses the kernel Sequence Seminorm tensor Square Extension le of base majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2241-L2313
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2241-L2313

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
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (M : ℤ → MKernel k) (G : ℕ → ℤ → MKernel k)
    (phi : ℤ → ℝ → ℝ) (A : ℝ≥0∞)
    (hM : ∀ j, MemW0 (M j))
    (hM_nonneg : ∀ j x, 0 ≤ M j x)
    (hG : ∀ N j, MemW0 (G N j))
    (hG_nonneg : ∀ N j x, 0 ≤ G N j x)
    (hG_sum : ∀ j x, Summable (fun N => G N j x))
    (hM_le : ∀ j x, M j x ≤ ∑' N, G N j x)
    (hphi : ∀ j, MemW0 (phi j))
    (hpartial : ∀ N, kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (fun x => ∑ r ∈ Finset.range N, G r j x) (phi j)) ≤ A) :
    kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (M j) (phi j)) ≤ A := by sorry
