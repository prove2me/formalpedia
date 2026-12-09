-- Prove2me | Theorems.hex_2c.hex_b4.Thm_PPSLattice_construction46_finite_coin_realization_with_positive_smudging
-- name    : PPSLattice.construction46_finite_coin_realization_with_positive_smudging
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:10:21.835153+00:00
-- url     : https://prove2.me/theorems/2cb4ffba-a49d-5f5c-8694-6ea8209f60f5
-- title:
--   Finite-coin realization with the positive smudging margin
-- statement:
--   The exact finite-coin realization also supplies the strengthened smudging inequality with max(1, ceil(log2 N)) for the very same parameters used by both experiments.
-- source:
--   Definition 4.1, Construction 4.6 and Corollary 4.30 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Theorems.hex_a9.hex_35.Thm_PPSLattice_lweRegime_exists_valid_finite_params_with_positive_smudging
import Theorems.hex_b7.hex_1b.Thm_PPSLattice_FiniteCoins_totalFiniteConstruction46_properties
import Theorems.hex_97.hex_f2.Thm_PPSLattice_FiniteCoins_rawActualFiniteGames_negligible_gap
import Theorems.hex_a4.hex_c1.Thm_PPSLattice_FiniteCoins_rawCipherRecode_game_simulation
open QAlgorithms.Complexity
open PPSLattice PPSLattice.FiniteCoins
set_option autoImplicit false

theorem PPSLattice.construction46_finite_coin_realization_with_positive_smudging
    (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hreg : LWERegime ε q χ) (hLWE : LWEHard q χ)
    (H : HomEval) (c : ℕ) (hHe : H.Efficient) (hH : H.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hK : FigCompilerValid K sC)
    (F : SEPRF) (hFe : F.Efficient) (hF : F.IsSEPRF)
    (G : Garb) (hGe : G.Efficient) (hG : G.IsBlindGarb) :
    ∃ (P : Params) (E : PPS), P.Valid c ∧ LWEHardFor P ∧
      (∀ k : ℕ, ∃ lam0 : ℕ, ∀ lam ≥ lam0, ∀ N ≥ 1,
        (lam : ℝ)^k * P.chi lam N * (max 1 (Nat.clog 2 N) : ℕ) * Real.sqrt (P.m lam N) *
          (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N) ∧
      E.Efficient ∧ E.Correct ∧ E.FullyCompact ∧ E.PkUniform ∧
      ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
        ∃ B : RestrictedDec.Adversary, B.Valid ∧
          NoisyOWMPC.Negligible (fun lam ↦
            |((ppsGame payload E A lam) true).toReal -
              ((ppsGame payload (construction46 P K sC H F G) B lam) true).toReal|) := by sorry
