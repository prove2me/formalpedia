-- Prove2me | solution 1 for ChoresWMMS.claim_6_chain_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:50:19.150407+00:00
-- url     : https://prove2.me/submissions/2c2c5f76-6366-4073-9a23-74a663ccbad8

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace C6E

open Finset

variable {n m : ℕ}

theorem gw_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r : ℕ) (h1 : 1 ≤ r)
    (hk : r ≤ numGroups I) : 0 < groupWeight I r := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hk⟩]
  have hm := (weightValues I).orderEmbOfFin_mem rfl
    ⟨numGroups I - r, by simp only [numGroups] at *; omega⟩
  have key : ∀ x ∈ weightValues I, 0 < x := by
    intro x hx
    simp only [weightValues, mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact hv.1 a
  exact key _ hm

end C6E
end ChoresWMMS

open ChoresWMMS ChoresWMMS.C6E Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hv : I.Valid)
    (i p : ℕ) (hi1 : 1 ≤ i) (hip : i < p) (hik : i ≤ numGroups I) :
    threshold I i * groupWeight I i = ∑ q ∈ Ico 1 i, groupTotal I q ∧
    (threshold I i + groupSize I i) * groupWeight I i +
        ∑ q ∈ Ico (i + 1) p, (groupSize I q : ℝ) * groupWeight I q =
      ∑ q ∈ Ico 1 p, groupTotal I q := by
  have hw := gw_pos I hv i hi1 hik
  have h1 : threshold I i * groupWeight I i = ∑ q ∈ Ico 1 i, groupTotal I q := by
    unfold threshold
    field_simp
  refine ⟨h1, ?_⟩
  rw [add_mul, h1]
  rw [← sum_Ico_consecutive _ hi1 hip.le, sum_eq_sum_Ico_succ_bot hip]
  unfold groupTotal
  ring
