-- Prove2me | Theorems.hex_00.hex_23.Thm_GlobalTheory_CompanionTheory_ConeNoether_isIntegral_trans_subalgebra
-- name    : GlobalTheory.CompanionTheory.ConeNoether.isIntegral_trans_subalgebra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:46.505663+00:00
-- url     : https://prove2.me/theorems/0023d68b-ff5e-55cf-9eed-29d927231173
-- title:
--   Cone Noether: is Integral trans subalgebra
-- statement:
--   The Cone Noether construction uses the is Integral trans subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L105-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L105-L116

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether

theorem GlobalTheory.CompanionTheory.ConeNoether.isIntegral_trans_subalgebra {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (A R : Subalgebra K S) (h : ∀ x ∈ A, IsIntegral R x) (s : S) (hs : IsIntegral A s) :
    IsIntegral R s := by sorry
