-- Prove2me | solution 1 for SuccinctArgOWF.Kilian.parallel_block_commitment
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:24.673321+00:00
-- url     : https://prove2.me/submissions/ecec6f6b-a02e-4600-b1b9-05507d53f172

import Mathlib
import Definitions.hex_b8.hex_3f.Def_SuccinctArgOWF_Kilian_Blocks

set_option autoImplicit false

namespace SuccinctArgOWF.Kilian

def zeroRoundCommit : Commit where
  n := 1
  ℓ := 0
  R := fun j => j.elim0
  R_ne := fun j => j.elim0
  σ := Unit
  init := fun _ => ()
  S := fun j => j.elim0
  Open := fun _ => []
  Ver := fun _ _ _ _ => false

theorem disproof_pbc : ¬ (∃ C : ℕ, ∀ (Ct : Commit) (N : ℕ), 0 < Ct.n → Ct.n ∣ N →
      (Ct.Complete → (constr61 Ct N).Complete) ∧
      (∀ (t L : ℕ) (A : Adv), A.RunsWithin t [] (Set.range (constr61 Ct N).selSched) →
        (constr61 Ct N).SelSizeLe A t L →
        (constr61 Ct N).selProb false A t ≤
          (((L + Ct.n - 1) / Ct.n + 1 : ℕ) : ℝ) * Ct.bind (C * t)) ∧
      (∀ dt : ℕ, Ct.MsgLen dt →
        (constr61 Ct N).MsgLen (N * dt / Ct.n) ∧
          (constr61 Ct N).LocalVer (N * dt / Ct.n) (blockJ Ct.n dt))) := by
  rintro ⟨C, hC⟩
  have h := (hC zeroRoundCommit 1 (by decide) (by decide)).2.2 0 (fun _ _ ρ j => j.elim0)
  have h2 := h.2.1
  have h3 := h.2.2.1 1 1 (by show IsInterval 1 1 1; simp [IsInterval])
  simp [blockJ, zeroRoundCommit, IsInterval] at h3

end SuccinctArgOWF.Kilian

theorem solution : ¬ (∃ C : ℕ, ∀ (Ct : SuccinctArgOWF.Kilian.Commit) (N : ℕ), 0 < Ct.n → Ct.n ∣ N →
      (Ct.Complete → (SuccinctArgOWF.Kilian.constr61 Ct N).Complete) ∧
      (∀ (t L : ℕ) (A : SuccinctArgOWF.Kilian.Adv), A.RunsWithin t [] (Set.range (SuccinctArgOWF.Kilian.constr61 Ct N).selSched) →
        (SuccinctArgOWF.Kilian.constr61 Ct N).SelSizeLe A t L →
        (SuccinctArgOWF.Kilian.constr61 Ct N).selProb false A t ≤
          (((L + Ct.n - 1) / Ct.n + 1 : ℕ) : ℝ) * Ct.bind (C * t)) ∧
      (∀ dt : ℕ, Ct.MsgLen dt →
        (SuccinctArgOWF.Kilian.constr61 Ct N).MsgLen (N * dt / Ct.n) ∧
          (SuccinctArgOWF.Kilian.constr61 Ct N).LocalVer (N * dt / Ct.n) (SuccinctArgOWF.Kilian.blockJ Ct.n dt))) :=
  SuccinctArgOWF.Kilian.disproof_pbc
