-- Prove2me | Theorems.hex_19.hex_13.Thm_Ocampo_moorePi_pureBraid_disk_trivial
-- name    : Ocampo.moorePi_pureBraid_disk_trivial
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T09:47:59.179362+00:00
-- url     : https://prove2.me/theorems/19131be1-1db2-530e-acd3-7082833b6055
-- title:
--   Teorema 3.1.8 (1), disk case: $\pi_n(P(D^2)) = \{1\}$ for $n \ge 2$
-- statement:
--   Teorema 3.1.8 (Teorema 7), part 1, p. 83 of the thesis — the disk case.
--
--   Let $n \ge 2$ be a natural number and $q_0 \in F_{n+2}(D^2)$ a base configuration of $n + 2$ distinct ordered points of the disk. Then the Moore homotopy group
--
--   $$\pi_n\bigl(P(D^2)\bigr) \;=\; \mathrm{Brun}_{n+1}(D^2)\,\big/\,d_0\bigl(Q^1\mathrm{Brun}_{n+2}(D^2)\bigr)$$
--
--   is trivial: every one of its elements equals the identity. The thesis states part 1 for every surface $M$ different from $S^2$ and $\mathbb{R}P^2$; the disk $D^2$ is the instance formalized here. In other words, on the disk every Moore cycle is a Moore boundary — the disk contributes no Moore homotopy, and all homotopy information is carried by the sphere (part 2 of the same theorem, the mission's Goal 2).
--
--   **Formalization Note.** Stated as `∀ g : MoorePiPureBraid n Disk2 q₀, g = 1`, i.e. triviality of the group; no `Fin`-instance hypothesis is needed since triviality does not require an isomorphism.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Teorema 3.1.8 (Teorema 7), part 1 ($n \ge 2$, $M$ any surface other than $S^2$ and $\mathbb{R}P^2$; disk instance), p. 83.

import Mathlib
import Definitions.hex_a8.hex_79.Def_Ocampo_Surfaces
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian
import Definitions.hex_25.hex_3d.Def_Ocampo_QuasiBrunnian
import Definitions.hex_75.hex_9e.Def_Ocampo_MoorePiPureBraid

namespace Ocampo

theorem moorePi_pureBraid_disk_trivial (n : ℕ) (hn : 2 ≤ n)
    (q₀ : OrderedConfiguration (n + 2) Disk2) :
    ∀ g : MoorePiPureBraid n Disk2 q₀, g = 1 := by
  sorry

end Ocampo
