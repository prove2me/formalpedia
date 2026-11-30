-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.uniform_early_stopping_oracle_iteration_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:15:51.189782+00:00
-- url     : https://prove2.me/submissions/5e57459a-ca68-4455-80c5-75fb9c92525b

import Theorems.hex_81.hex_11.Thm_StudentTeacher976_Adaptivity_uniform_early_stopping_with_prefix_orbit_bounds

set_option autoImplicit false

section
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (F C : Word → Word)
    (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFP i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by
  exact uniform_early_stopping_with_prefix_orbit_bounds i F C hF hC prep hp B D
    (fun x hx j hj _ => horbit x hx j hj)
end
