-- Prove2me | Theorems.hex_26.hex_2e.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_cT_mul_map
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.cT_mul_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:34:48.551963+00:00
-- url     : https://prove2.me/theorems/262e9e82-60bc-542f-a655-59bbc6f52d3c
-- title:
--   Iwasawa: c T mul map
-- statement:
--   The Iwasawa construction uses the c T mul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L147-L154

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Iwasawa
variable {R : Type} [CommRing R] (c : R →+* R) (𝔬 : Subring R)
variable {n r : ℕ}

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.cT_mul_map {A B : Type} [CommRing A] [CommRing B] (s : A →+* A) (c : B →+* B) (f : A →+* B)
    (h : ∀ t, c (f t) = f (s t)) {k l : ℕ} (M : Matrix (Fin n) (Fin k) A) (Jm : Matrix (Fin n) (Fin n) A)
    (N : Matrix (Fin n) (Fin l) A) :
    cT c (M.map f) * Jm.map f * N.map f = (cT s M * Jm * N).map f := by sorry
