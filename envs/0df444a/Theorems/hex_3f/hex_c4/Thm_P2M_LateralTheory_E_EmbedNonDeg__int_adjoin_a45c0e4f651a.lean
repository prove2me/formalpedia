-- Prove2me | Theorems.hex_3f.hex_c4.Thm_P2M_LateralTheory_E_EmbedNonDeg__int_adjoin_a45c0e4f651a
-- name    : P2M_LateralTheory_E_EmbedNonDeg__int_adjoin_a45c0e4f651a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:05.180134+00:00
-- url     : https://prove2.me/theorems/3fc41d9c-4a87-5fed-86d6-37fd535cf01a
-- title:
--   P2 M Lateral Theory E Embed Non Deg  int adjoin a45c0e4f651a: P2 M Lateral Theory E Embed Non Deg  int adjoin a45c0e4f651a
-- statement:
--   The P2 M Lateral Theory E Embed Non Deg  int adjoin a45c0e4f651a construction uses the P2 M Lateral Theory E Embed Non Deg  int adjoin a45c0e4f651a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L20-L32

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂

theorem P2M_LateralTheory_E_EmbedNonDeg__int_adjoin_a45c0e4f651a {A S K : Type} [CommRing A] [CommRing S] [Field K] [Algebra A K]
    (f : Polynomial A →+* S) (hf : f.IsIntegral) (φ : S →+* K) (t : K)
    (hc : ∀ a, φ (f (Polynomial.C a)) = algebraMap A K a) (hX : φ (f Polynomial.X) = t) (x : S) :
    IsIntegral (Algebra.adjoin A {t}) (φ x) := by sorry

alias «LateralTheory».«E».«EmbedNonDeg₂».«int_adjoin» := P2M_LateralTheory_E_EmbedNonDeg__int_adjoin_a45c0e4f651a
