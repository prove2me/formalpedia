-- Prove2me | solution 1 for ChoresWMMS.claim_8_kappa_block_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:03:33.318213+00:00
-- url     : https://prove2.me/submissions/fa6a2dcb-57c1-4ab5-94d8-ac84ff9ec26a

import Theorems.hex_50.hex_16.Thm_ChoresWMMS_proxy_cost_values

open ChoresWMMS Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m)) (r : ℕ)
    (hrk : r ≤ numGroups I) (L : ℕ) (hL : threshold I r = L) (d : ℕ) (hd : d ≤ L) :
    (∀ h : ℕ, h ≤ L → proxyCost I r h = groupWeight I r) ∧
    proxySum I r (d + 1) L = ((L - d : ℕ) : ℝ) * groupWeight I r := by
  have h1 : ∀ h : ℕ, h ≤ L → proxyCost I r h = groupWeight I r := by
    intro h hh
    have hn : (0 : ℝ) ≤ ∑ s ∈ Icc r r, (groupSize I s : ℝ) := by positivity
    have hh' : (h : ℝ) ≤ L := by exact_mod_cast hh
    exact (proxy_cost_values I r h).1 r le_rfl hrk (by rw [hL]; linarith) (Or.inl rfl)
  refine ⟨h1, ?_⟩
  unfold proxySum
  have : ∑ h ∈ Icc (d + 1) L, proxyCost I r h = ∑ _h ∈ Icc (d + 1) L, groupWeight I r :=
    sum_congr rfl (fun h hh => h1 h (mem_Icc.1 hh).2)
  rw [this, sum_const, Nat.card_Icc, nsmul_eq_mul]
  congr 2
  omega
