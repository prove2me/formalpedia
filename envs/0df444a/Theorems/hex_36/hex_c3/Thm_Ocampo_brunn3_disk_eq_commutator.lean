-- Prove2me | Theorems.hex_36.hex_c3.Thm_Ocampo_brunn3_disk_eq_commutator
-- name    : Ocampo.brunn3_disk_eq_commutator
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T09:46:49.239751+00:00
-- url     : https://prove2.me/theorems/36c39759-2e95-5314-a5aa-29d09ddd5d1f
-- title:
--   Corolário 2.1.4: $\mathrm{Brun}_3(D^2) = [P_3(D^2), P_3(D^2)]$
-- statement:
--   Corolário 2.1.4, §2.1, p. 40 of the thesis.
--
--   For every base configuration $p_0 \in F_3(D^2)$ of three distinct ordered points of the disk,
--
--   $$\mathrm{Brun}_3(D^2) \;=\; \bigl[\,P_3(D^2),\, P_3(D^2)\,\bigr],$$
--
--   i.e. the Brunnian braid group on three strands of the disk — the intersection of the kernels of the three face homomorphisms $d_0, d_1, d_2$ — equals the commutator subgroup of the pure braid group $P_3(D^2)$ at the same base configuration.
--
--   This is the exactness step $\mathrm{Brun}_3(D^2) = \Gamma_2(P_3(D^2))$ of the lower central series of the pure braid group of the disk from which the disk computations of the thesis start (used, e.g., at the resumo item and in §2.2).
--
--   **Formalization Note.** Stated as equality of subgroups of `PureBraidGroup 3 Disk2 p₀`; Mathlib's root-level `commutator G` is the commutator subgroup $[G, G]$.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Corolário 2.1.4, §2.1, p. 40 ("O grupo de tranças Brunnianas com 3 cordas sobre o disco é igual ao grupo comutador do grupo de tranças puras", $\mathrm{Brun}_3(D^2) = [P_3, P_3]$).

import Mathlib
import Definitions.hex_a8.hex_79.Def_Ocampo_Surfaces
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian

namespace Ocampo

theorem brunn3_disk_eq_commutator (p₀ : OrderedConfiguration 3 Disk2) :
    Brunnian 3 Disk2 p₀ = commutator (PureBraidGroup 3 Disk2 p₀) := by
  sorry

end Ocampo
