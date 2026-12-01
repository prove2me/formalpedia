-- Prove2me | Theorems.hex_26.hex_96.Thm_LubyRackoff_hcoeff
-- name    : LubyRackoff.hcoeff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:49:49.556336+00:00
-- url     : https://prove2.me/theorems/2696cb5b-a03d-5270-bc4a-c0ac63fc91ad
-- title:
--   H-coefficient lemma
-- statement:
--   Let $D$ be a distinguisher, $\mathcal O_1(\omega_1)$ (real) and $\mathcal O_2(\omega_2)$ (ideal) oracles with $\omega_1,\omega_2$ uniform on nonempty finite sets, and $\mathrm{good}$ a set of transcripts. For a transcript $\tau$ let $p_i(\tau)$ be the probability that $\mathcal O_i$ answers every query of $\tau$ as recorded. Suppose $\varepsilon_1\ge 0$, every good transcript $\tau$ that $D$ can produce in the ideal world satisfies $p_1(\tau)\ge(1-\varepsilon_1)\,p_2(\tau)$, and $D$ produces a transcript that is not good in the ideal world with probability at most $\varepsilon_2$. Then
--   $$\mathrm{Adv}(D)\le\varepsilon_1+\varepsilon_2.$$
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Definitions.hex_f6.hex_f4.Def_LubyRackoff

namespace LubyRackoff

/-- Patarin's H-coefficient technique. `O₁` is the real world and `O₂` the ideal one.
If every good transcript that `D` can see in the ideal world is at least `(1 - ε₁)` times
as likely to be consistent with the real oracle as with the ideal one, and the ideal
world produces a bad transcript with probability at most `ε₂`, then `D` has advantage
at most `ε₁ + ε₂`. -/
theorem hcoeff {X Y Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (D : Dist X Y) (O₁ : Ω₁ → X → Y) (O₂ : Ω₂ → X → Y) (good : List (X × Y) → Prop)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hgood : ∀ ω₂ : Ω₂, good (D.transcript (O₂ ω₂)) →
      (1 - ε₁) * prob (fun ω : Ω₂ => ∀ p ∈ D.transcript (O₂ ω₂), O₂ ω p.1 = p.2)
        ≤ prob (fun ω : Ω₁ => ∀ p ∈ D.transcript (O₂ ω₂), O₁ ω p.1 = p.2))
    (hbad : prob (fun ω : Ω₂ => ¬ good (D.transcript (O₂ ω))) ≤ ε₂) :
    adv D O₁ O₂ ≤ ε₁ + ε₂ := by
  sorry

end LubyRackoff
