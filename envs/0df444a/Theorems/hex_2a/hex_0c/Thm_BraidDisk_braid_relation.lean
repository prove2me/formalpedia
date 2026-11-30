-- Prove2me | Theorems.hex_2a.hex_0c.Thm_BraidDisk_braid_relation
-- name    : BraidDisk.braid_relation
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T02:03:04.545212+00:00
-- url     : https://prove2.me/theorems/2a0c6ebd-0c82-5294-934c-390de19fe431
-- title:
--   Braid relation $\sigma_i\sigma_{i+1}\sigma_i = \sigma_{i+1}\sigma_i\sigma_{i+1}$
-- statement:
--   The first family of Artin's defining relations, realized geometrically: in $B_n$ the classes of the elementary braids satisfy the braid relation of order 3,
--
--   $$[\sigma_i][\sigma_{i+1}][\sigma_i] = [\sigma_{i+1}][\sigma_i][\sigma_{i+1}],\qquad i + 2 \le n.$$
--
--   Here $[\sigma_i]$ denotes the class of the elementary braid `eBraid n i` in the quotient group `BraidGroup n`, and the index $i + 1$ is the next element of $\mathrm{Fin}(n-1)$. This is one half of the relation set (1-2) that the isomorphism of the goal theorem must respect (the source's Teorema 2.3.11, first displayed relation line).
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.3, Teorema 2.3.11, p. 52 (relation (1-2))

import Mathlib
import Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid

namespace BraidDisk
open scoped unitInterval

theorem braid_relation (n : ℕ) (i : Fin (n - 1)) (hi : (i : ℕ) + 2 < n) :
    braidClass (eBraid n i) * braidClass (eBraid n ⟨(i : ℕ) + 1, by omega⟩)
        * braidClass (eBraid n i)
      = braidClass (eBraid n ⟨(i : ℕ) + 1, by omega⟩) * braidClass (eBraid n i)
        * braidClass (eBraid n ⟨(i : ℕ) + 1, by omega⟩) := by
  sorry

end BraidDisk
