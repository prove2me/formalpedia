-- Prove2me | solution 1 for ChoresWMMS.wmms_makespan_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:17:34.426662+00:00
-- url     : https://prove2.me/submissions/a5cda48c-2080-45a3-b8d2-e184aaf3f7d4

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Definitions.hex_3e.hex_ed.Def_HochbaumShmoys_Uniform_Packing

open ChoresWMMS HochbaumShmoys.Uniform Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m)) (i : Fin n) :
    (∀ A : Fin m → Fin n, unfairness I i A = makespan (I.v i) I.w A) ∧
      WMMS I i = I.w i * (univ : Finset (Fin m → Fin n)).inf' univ_nonempty
        (fun A => makespan (I.v i) I.w A) := by
  have h1 : ∀ A : Fin m → Fin n, unfairness I i A = makespan (I.v i) I.w A := by
    intro A
    unfold unfairness makespan machineTime
    rw [Finset.sup'_univ_eq_ciSup]
    congr 1
    funext j
    rw [Instance.cost, bundle, Finset.sum_div]
  refine ⟨h1, ?_⟩
  unfold WMMS
  congr 1
  exact Finset.inf'_congr univ_nonempty rfl (fun A _ => h1 A)
