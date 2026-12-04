-- Prove2me | Theorems.hex_14.hex_22.Thm_GlobalTheory_CompanionTheory_KFin_LeviPt_levi_core
-- name    : GlobalTheory.CompanionTheory.KFin.LeviPt.levi_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:27:42.259244+00:00
-- url     : https://prove2.me/theorems/1422318c-9e72-50de-be04-edc837b5b5a8
-- title:
--   Levi Pt: levi core
-- statement:
--   The Levi Pt construction uses the levi core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockTriangularMemMinimalParabolic.lean#L31-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockTriangularMemMinimalParabolic.lean#L31-L226

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_21.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.LeviPt
variable {K : Type} [CommRing K] (c : K →+* K)

theorem GlobalTheory.CompanionTheory.KFin.LeviPt.levi_core (hc : ∀ x, c (c x) = x) {n r : ℕ} {Jh : Matrix (Fin n) (Fin n) K}
    {Xa Ya : Matrix (Fin n) (Fin r) K} {Xd Yd : Matrix (Fin r) (Fin n) K}
    (hJ : cT c Jh = Jh) (hXd : Xd = cT c Xa * Jh) (hYd : Yd = cT c Ya * Jh)
    (hxx : Xd * Xa = 0) (hyy : Yd * Ya = 0) (hxy : Xd * Ya = 1)
    (g : GL (Fin n) K) (hg : cT c (g : Matrix (Fin n) (Fin n) K) * Jh * (g : Matrix (Fin n) (Fin n) K) = Jh)
    (B : Matrix (Fin r) (Fin r) K) (hBt : B.BlockTriangular id)
    (hB : (g : Matrix (Fin n) (Fin n) K) * Xa = Xa * B)
    (L : Matrix (Fin n) (Fin n) K)
    (hL : L = Xa * diagonal (fun i => (Yd * (g : Matrix (Fin n) (Fin n) K) * Xa) i i) * Yd
      + Ya * diagonal (fun i => (Xd * (g : Matrix (Fin n) (Fin n) K) * Ya) i i) * Xd
      + (1 - Xa * Yd - Ya * Xd) * (g : Matrix (Fin n) (Fin n) K) * (1 - Xa * Yd - Ya * Xd)) :
    ∃ u : GL (Fin n) K, (u : Matrix (Fin n) (Fin n) K) = L ∧ cT c L * Jh * L = Jh ∧
      (∃ d, L * Xa = Xa * diagonal d) ∧ (∃ d', L * Ya = Ya * diagonal d') ∧
      (∃ B' : Matrix (Fin r) (Fin r) K, B'.BlockTriangular id ∧ (∀ i, B' i i = 1) ∧
        ((u⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) * Xa = Xa * B') ∧
      ∀ z : Fin n → K, Xd *ᵥ z = 0 → ∃ a : Fin r → K,
        (((u⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) - 1) *ᵥ z = Xa *ᵥ a := by sorry
