-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_global_snf_div_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:16:55.507737+00:00
-- url     : https://prove2.me/submissions/7a1820fd-fe9d-4373-adee-226010b2bc43

theorem solution (k lam v : Int) :
    ((1 : Int) ∣ lam) ∧ (lam ∣ lam * v) ∧ (lam * v ∣ k * (lam * v)) := by
  refine ⟨Int.one_dvd lam, ⟨v, rfl⟩, ⟨k, ?_⟩⟩
  exact Int.mul_comm k (lam * v)
