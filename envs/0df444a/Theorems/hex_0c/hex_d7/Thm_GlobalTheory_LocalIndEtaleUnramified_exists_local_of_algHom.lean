-- Prove2me | Theorems.hex_0c.hex_d7.Thm_GlobalTheory_LocalIndEtaleUnramified_exists_local_of_algHom
-- name    : GlobalTheory.LocalIndEtaleUnramified.exists_local_of_algHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:09:09.733806+00:00
-- url     : https://prove2.me/theorems/0cd7f3d5-7d13-40fb-98b2-934cf0e627d3
-- title:
--   Local Ind Etale Unramified: exists local of alg Hom
-- statement:
--   The Local Ind Etale Unramified construction uses the exists local of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsLocalUnramifiedOfIsIndEtale.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsLocalUnramifiedOfIsIndEtale.lean#L8-L44

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalUnramifiedOfIsIndEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory IsLocalRing
open GlobalTheory GlobalTheory.LocalIndEtaleUnramified

theorem GlobalTheory.LocalIndEtaleUnramified.exists_local_of_algHom {A S B : Type} [CommRing A] [IsLocalRing A] [CommRing S]
    [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)] [CommRing B] [Algebra A B]
    [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B] (g : B →ₐ[A] S) (b : B) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : Algebra A L)
      (_ : IsLocalHom (algebraMap A L)) (_ : Algebra.FormallyUnramified A L)
      (_ : Algebra.EssFiniteType A L) (φ : L →ₐ[A] S) (_ : IsLocalHom φ) (x : L),
      φ x = g b := by sorry
