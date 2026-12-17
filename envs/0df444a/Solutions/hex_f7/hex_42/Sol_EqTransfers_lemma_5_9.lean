-- Prove2me | solution 1 for EqTransfers.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:54:17.57769+00:00
-- url     : https://prove2.me/submissions/cd885a13-709a-4626-b7e8-757dbf2a5130

import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private theorem pureGap (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (i : Fin N) (c : S i) :
    AGT.expectedPayoff u (unilDev π i c) i -
      (AGT.expectedPayoff u π i + ∑ j ∈ univ.erase i, transferPayment u π j i) ≤
      (∑ j, AGT.expectedPayoff u (unilDev π i c) j) - socialWelfare u π := by
  classical
  have hm : ∑ j ∈ univ.erase i, pairDevMin u π j i ≤
      ∑ j ∈ univ.erase i, AGT.expectedPayoff u (unilDev π i c) j :=
    sum_le_sum fun j _ => inf'_le _ (mem_univ c)
  unfold socialWelfare transferPayment
  rw [sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (AGT.expectedPayoff u π) (mem_univ i)]
  linarith

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (η : ℝ) (hη : 0 < η) (t : ℕ) (ht : 1 ≤ t) :
    ∀ i (c : S i),
      AGT.expectedPayoff u (unilDev (pgaIter u η t) i c) i -
          (AGT.expectedPayoff u (pgaIter u η t) i +
            ∑ j ∈ univ.erase i, transferPayment u (pgaIter u η t) j i) ≤
        ⨆ x : (Σ k, S k),
          ((∑ j, AGT.expectedPayoff u (unilDev (pgaIter u η t) x.1 x.2) j) -
            socialWelfare u (pgaIter u η t)) := by
  intro i c
  let f := fun x : Σ k, S k => (∑ j, AGT.expectedPayoff u (unilDev (pgaIter u η t) x.1 x.2) j) - socialWelfare u (pgaIter u η t)
  exact (pureGap u _ i c).trans (le_ciSup (Set.finite_range f).bddAbove (⟨i,c⟩ : Σ k, S k))
