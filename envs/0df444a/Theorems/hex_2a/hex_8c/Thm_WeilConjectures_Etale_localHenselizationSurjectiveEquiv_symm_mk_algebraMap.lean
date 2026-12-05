-- Prove2me | Theorems.hex_2a.hex_8c.Thm_WeilConjectures_Etale_localHenselizationSurjectiveEquiv_symm_mk_algebraMap
-- name    : WeilConjectures.Etale.localHenselizationSurjectiveEquiv_symm_mk_algebraMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:10.458695+00:00
-- url     : https://prove2.me/theorems/2a8c206c-69b8-51d2-9da2-0b7ec832e1ef
-- title:
--   The henselization of a quotient on elements
-- statement:
--   For a surjective map $\pi:L\to B$ of local rings and $l\in L$, the inverse of `localHenselizationSurjectiveEquiv π hπ` sends the class of $l$ to the image of $\pi(l)$ in the henselization of $B$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Definitions.hex_ce.hex_1b.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy1
import Definitions.hex_95.hex_ca.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy2
import Definitions.hex_e7.hex_61.Def_WeilConjectures_Etale_LocalHenselizationSurjectiveEquivHeavy
import Mathlib
import Definitions.hex_4b.hex_3c.Def_WeilConjectures_ArtinApprox_ReductionHensel

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale.Henselization

theorem WeilConjectures.Etale.localHenselizationSurjectiveEquiv_symm_mk_algebraMap
    {L B : Type u} [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
    (π : L →+* B) (hπ : Function.Surjective π) (l : L) :
    (localHenselizationSurjectiveEquiv π hπ).symm
      (Ideal.Quotient.mk ((RingHom.ker π).map
        (algebraMap L (pairHenselization (maximalIdeal L))))
          (algebraMap L (pairHenselization (maximalIdeal L)) l)) =
      algebraMap B (pairHenselization (maximalIdeal B)) (π l) := by sorry
