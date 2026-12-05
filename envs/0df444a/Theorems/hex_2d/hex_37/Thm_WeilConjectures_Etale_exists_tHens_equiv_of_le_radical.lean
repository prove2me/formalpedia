-- Prove2me | Theorems.hex_2d.hex_37.Thm_WeilConjectures_Etale_exists_tHens_equiv_of_le_radical
-- name    : WeilConjectures.Etale.exists_tHens_equiv_of_le_radical
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:22.132779+00:00
-- url     : https://prove2.me/theorems/2d37cdd1-a96e-566a-a451-13a627a85fcf
-- title:
--   Henselization along an ideal of definition
-- statement:
--   Let $S$ be a noetherian local ring and $I\subseteq\mathfrak m_S\subseteq\sqrt I$. Then the henselization of $S[t]$ along $I[t]+(t)$ is isomorphic to the one along $\mathfrak m_S[t]+(t)$, compatibly with $S$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.6 (tag 0F0L), p. 37. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.7 (tag 09XJ), p. 32. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial IsLocalRing WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.Etale.Henselization
universe u

theorem WeilConjectures.Etale.exists_tHens_equiv_of_le_radical (S : Type) [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (I : Ideal S) (hI : I ≤ maximalIdeal S)
    (hrad : maximalIdeal S ≤ I.radical) :
    ∃ e : THens S I ≃+* THens S (maximalIdeal S),
      ∀ s, e (tBase S I s) = tBase S (maximalIdeal S) s := by sorry
