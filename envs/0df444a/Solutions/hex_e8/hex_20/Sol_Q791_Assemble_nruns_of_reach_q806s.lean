-- Prove2me | solution 1 for Q791.Assemble.nruns_of_reach_q806s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:32.060038+00:00
-- url     : https://prove2.me/submissions/21a5ab57-3644-4944-b8a0-e91811c98186

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000

section
-- module Solutions.Q806S.Q791.Assemble
/-!
# q791: the ChaCha20 methods' `CtCallOut`s (M13/M14 at `ae = .chacha`)

`Q789.ctCallOut_of_nruns` gives two admissible entry states `s₁ s₂`; the pair
`S b = cond b s₂ s₁` meets every slice's hypotheses, and a case split on public conditions of `p`
picks the slice. Its `Reach k S S Q` (the `sp` side condition being trivial) gives the runs.
-/

open Arm64 ChachaPolyCt

namespace Q791.Assemble

/-- A slice's `Reach` from the pair, converted to the conclusion of `ctCallOut_of_nruns`'s
hypothesis. -/
theorem nruns_of_reach_q806s_oai {k : State → State} {W : Type} {s₁ s₂ : State} {SO : Secrets}
    {Post : W → State → State → Prop}
    (h : Q789.Reach k (pair s₁ s₂) (pair s₁ s₂) (fun S' => (∀ b, ImageLoaded (S' b)) ∧
      ∃ w : W, LowEq SO (S' false) (S' true) ∧
        ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
          Post w (pair s₁ s₂ b) (S' b))) :
    ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (Q789.NStop s₁) s₁ s₁' tr₁ ∧
      RunTo (kernelProgram k) (Q789.NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
      ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ w, LowEq SO s₁' s₂' ∧
        (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post w s₁ s₁') ∧
        (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post w s₂ s₂') := by
  obtain ⟨tr, S', hr, hc, he, hil, w, hlow, hp⟩ := h (fun _ => Nat.le_refl _)
  exact ⟨S' false, S' true, tr false, tr true, hr false, hr true, hc false, hc true, he,
    hil false, hil true, w, hlow, hp false, hp true⟩

end Q791.Assemble
end

theorem solution : type_of% @Q791.Assemble.nruns_of_reach_q806s_oai := @Q791.Assemble.nruns_of_reach_q806s_oai
