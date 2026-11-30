-- Prove2me | Theorems.hex_18.hex_bc.Thm_BraidDisk_artin_hom_exists
-- name    : BraidDisk.artin_hom_exists
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T02:04:56.267626+00:00
-- url     : https://prove2.me/theorems/18bc9543-6c74-5177-ba2a-6ed882dd16ac
-- title:
--   The homomorphism $B_n^{geo} \to B_n^{pres}$ sending $[\sigma_i]$ to $\sigma_i$
-- statement:
--   The homomorphism from the geometric braid group back to the abstractly presented group: there exists a group homomorphism $f : B_n^{\mathrm{geo}} \to_* B_n^{\mathrm{pres}}$ sending the class of each elementary geometric braid to the corresponding abstract generator,
--
--   $$\forall\, i \in \mathrm{Fin}(n-1),\quad f\big([\sigma_i^{\mathrm{geo}}]\big) = \sigma_i^{\mathrm{pres}}.$$
--
--   Existence of $f$ is exactly what the two relation milestones (the geometric braid relation of order 3 and far commutativity) buy, by the universal property of the group presented by generators and relations: the assignment $\sigma_i^{\mathrm{pres}} \mapsto [\sigma_i^{\mathrm{geo}}]$ respects (1-1) and (1-2), so it descends to $B_n^{\mathrm{pres}}$. This homomorphism is the other half of the assembly of the goal isomorphism.
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.3, Teorema 2.3.11, p. 52

import Mathlib
import Definitions.hex_e7.hex_67.Def_BraidsLinksMCG_ArtinBraidGroup
import Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid

namespace BraidDisk
open scoped unitInterval

theorem artin_hom_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : BraidGroup n →* BraidsLinksMCG.ArtinBraidGroup n,
      ∀ i : Fin (n - 1), f (braidClass (eBraid n i)) = BraidsLinksMCG.sigma i := by
  sorry

end BraidDisk
