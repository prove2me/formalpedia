-- Prove2me | Theorems.hex_20.hex_45.Thm_WeilConjectures_Etale_localHenselization_local_and_maximalIdeal
-- name    : WeilConjectures.Etale.localHenselization_local_and_maximalIdeal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:29.827465+00:00
-- url     : https://prove2.me/theorems/2045dfd7-9382-5aa5-a2b0-efaed05736e2
-- title:
--   The henselization is local with maximal ideal $\mathfrak m R^h$
-- statement:
--   For a local ring $R$, its henselization $R^h$ is local with maximal ideal $\mathfrak m_RR^h$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.1 (tag 07QM), p. 113. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization

theorem WeilConjectures.Etale.localHenselization_local_and_maximalIdeal
    (R : Type u) [hRingR : CommRing R] [hLocalR : IsLocalRing R] :
    IsLocalRing (pairHenselization (maximalIdeal R)) ∧
      maximalIdeal (pairHenselization (maximalIdeal R)) =
        (maximalIdeal R).map (algebraMap R (pairHenselization (maximalIdeal R))) := by sorry
