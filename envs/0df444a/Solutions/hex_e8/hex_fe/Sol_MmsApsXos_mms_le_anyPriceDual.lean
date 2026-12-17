-- Prove2me | solution 1 for MmsApsXos.mms_le_anyPriceDual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:28:16.109863+00:00
-- url     : https://prove2.me/submissions/0df41989-64d2-481e-be7b-e81130af2bbf

import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
open Finset AnyPriceShare.Bidding
theorem solution {m n : ℕ} (hn : 0 < n) (v : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    LittleCharity.MMS.mms v n S ≤ anyPriceDual (1 / (n : ℝ)) v S := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply ciSup_le
  intro f
  let B (i : Fin n) := S.filter (fun j => f j = i)
  let z := ⨅ i, v (B i)
  change z ≤ sSup _
  apply le_csSup
  · refine ⟨Finset.univ.sup' univ_nonempty v, ?_⟩
    rintro y ⟨w, hw, _, hy, _⟩
    by_contra! h
    have : ∑ T ∈ S.powerset, w T = 0 := sum_eq_zero fun T hT =>
      hy T hT ((le_sup' v (mem_univ T)).trans_lt h)
    linarith
  · have hB (i : Fin n) : B i ∈ S.powerset := mem_powerset.mpr (filter_subset _ _)
    let c := 1 / (n : ℝ)
    refine ⟨fun T => ∑ i : Fin n, if B i = T then c else 0, ?_, ?_, ?_, ?_⟩
    · rw [sum_comm]
      simp [hB, c, hn.ne']
    · intro T _
      apply sum_nonneg
      intro i _
      split <;> positivity [c]
    · intro T _ hT
      apply sum_eq_zero
      intro i _
      refine if_neg fun h => ?_
      have hi : z ≤ v (B i) := ciInf_le (Set.finite_range _).bddBelow i
      rw [h] at hi
      exact hT.not_ge hi
    · intro j hj
      rw [sum_comm]
      have hmem (i : Fin n) : B i ∈ S.powerset.filter (fun T => j ∈ T) ↔ f j = i := by
        simp [hB, B, hj]
      simp [hmem, c]
