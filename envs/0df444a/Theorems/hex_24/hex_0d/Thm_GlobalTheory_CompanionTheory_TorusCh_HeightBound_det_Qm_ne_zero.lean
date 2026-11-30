-- Prove2me | Theorems.hex_24.hex_0d.Thm_GlobalTheory_CompanionTheory_TorusCh_HeightBound_det_Qm_ne_zero
-- name    : GlobalTheory.CompanionTheory.TorusCh.HeightBound.det_Qm_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:26:36.366778+00:00
-- url     : https://prove2.me/theorems/240d738c-8abe-52db-b264-3232aca67087
-- title:
--   Height Bound: det Qm ne zero
-- statement:
--   The Height Bound construction uses the det Qm ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L204-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean#L204-L232

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.HeightBound
variable {K : Type} [Field K] {n r : ℕ}
variable {R : Type*} [CommRing R] [Algebra K R]
variable {v : Fin n → K} {h : Fin n → K[X]} {γ e : Matrix (Fin n) (Fin n) K}
variable {M : Matrix (Fin n) (Fin r) K} {N : Matrix (Fin r) (Fin n) K}

theorem GlobalTheory.CompanionTheory.TorusCh.HeightBound.det_Qm_ne_zero (hs : ∀ j, (Pi.single j 1 : Fin n → K) = v ᵥ* aeval γ (h j))
    (he : IsPrim γ e) (hNM : N * M = 1) (hMN : M * N = e) (x : Fin n → K) (hx : x ᵥ* e ≠ 0) :
    (Qm h γ M N x).det ≠ 0 := by sorry
