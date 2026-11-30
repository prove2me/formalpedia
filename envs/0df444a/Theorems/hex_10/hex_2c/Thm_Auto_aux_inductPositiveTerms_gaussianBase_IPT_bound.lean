-- Prove2me | Theorems.hex_10.hex_2c.Thm_Auto_aux_inductPositiveTerms_gaussianBase_IPT_bound
-- name    : Auto.aux_inductPositiveTerms.gaussianBase_IPT_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:48.355597+00:00
-- url     : https://prove2.me/theorems/102caa04-9392-4571-8c5c-b859df6b5625
-- title:
--   aux induct Positive Terms: gaussian Base IPT bound
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Base IPT bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1553-L1589
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1553-L1589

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

theorem Auto.aux_inductPositiveTerms.gaussianBase_IPT_bound
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {C C' : ℝ}
    (hC : 1 ≤ C')
    (hIPT : InductPositiveTerms n (k + 1) C' (by omega) (by omega) hC)
    (γ : GeometricParameters n) (hγ : γ.k = k)
    (i : Fin γ.k) (ι : MultiplierIndex γ)
    (w : aux_GaussianDominationWitness γ (by simpa [hγ] using hkn) i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) :
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j)) ≤
      ENNReal.ofReal
        (C' * Real.rpow
          (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) : ℝ)
          (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by sorry
