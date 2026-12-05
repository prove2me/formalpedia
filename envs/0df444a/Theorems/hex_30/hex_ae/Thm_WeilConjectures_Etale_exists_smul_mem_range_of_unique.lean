-- Prove2me | Theorems.hex_30.hex_ae.Thm_WeilConjectures_Etale_exists_smul_mem_range_of_unique
-- name    : WeilConjectures.Etale.exists_smul_mem_range_of_unique
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:31.130591+00:00
-- url     : https://prove2.me/theorems/30ae47fb-679a-52e6-82a9-7a362503c81e
-- title:
--   A unique prime with trivial residue extension is reached after inverting one element
-- statement:
--   Let $B\to T$ be finite, $r$ a prime of $B$ and $R$ the unique prime of $T$ over $r$, with $\kappa(r)\simeq\kappa(R)$. There is $b\notin r$ such that $b\,T\subseteq$ image of $B$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u
variable {B T : Type u} [CommRing B] [CommRing T] [Algebra B T] [Module.Finite B T]
  [Algebra.Etale B T] (r : Ideal B) [r.IsPrime] (R : Ideal T) [R.IsPrime] [R.LiesOver r]
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.exists_smul_mem_range_of_unique
    (hR : ∀ R' : Ideal T, R'.IsPrime → R'.LiesOver r → R' = R)
    (hκ : Function.Bijective (Ideal.ResidueField.mapₐ r R (Algebra.ofId B T) (R.over_def r))) :
    ∃ b ∉ r, ∀ t : T, ∃ β : B, b • t = algebraMap B T β := by sorry
