-- Prove2me | solution 1 for PrivPrivSPA.proposition_H_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:51:44.339821+00:00
-- url     : https://prove2.me/submissions/2fc59ae7-2eae-4f76-9ac4-25f3c5d951e7

import Theorems.hex_95.hex_b8.Thm_PrivPrivSPA_theorem_3_1
import Theorems.hex_e1.hex_84.Thm_PrivPrivSPA_surplus_add_revenue
open PrivPrivSPA
theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsBNE σ ∧ I.IsEfficient σ ∧ I.revenue σ = P.welMax ∧ I.surplus σ = 0 := by
  obtain ⟨S,ms,I,σ,_,hσ,he,hr⟩ := theorem_3_1 hN P hP
  have h := surplus_add_revenue hN P S I σ (fun i => (hσ.1 i).1)
  rw [hr,show I.welfare σ = P.welMax from he] at h
  exact ⟨S,ms,I,σ,hσ,he,hr,by linarith⟩
