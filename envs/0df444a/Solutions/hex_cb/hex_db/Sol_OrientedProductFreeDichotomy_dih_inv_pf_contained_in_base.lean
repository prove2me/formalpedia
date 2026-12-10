-- Prove2me | solution 1 for OrientedProductFreeDichotomy.dih_inv_pf_contained_in_base
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:43:52.309154+00:00
-- url     : https://prove2.me/submissions/a1344893-4ab6-4aa8-9542-68ffba2e3a73

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (S : H × Bool → Prop)
    (hInvPF : IsInvPF (dihOps Hops) S) (h : H) : ¬ S (h, true) := by
  intro ht
  have hinv := hInvPF.2 (h, true) ht
  exact hinv ht
