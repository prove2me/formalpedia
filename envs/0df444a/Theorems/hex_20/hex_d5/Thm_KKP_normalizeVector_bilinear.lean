-- Prove2me | Theorems.hex_20.hex_d5.Thm_KKP_normalizeVector_bilinear
-- name    : KKP.normalizeVector_bilinear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:32.281396+00:00
-- url     : https://prove2.me/theorems/20d5dbab-dc15-573e-a877-2f0310702f1a
-- title:
--   KKP: normalize Vector bilinear
-- statement:
--   The KKP construction uses the normalize Vector bilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L67-L73
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L67-L73

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.normalizeVector_bilinear {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (u v : n → ℝ) :
    normalizeVector u ⬝ᵥ A *ᵥ normalizeVector v =
      (u ⬝ᵥ A *ᵥ v) / (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) := by sorry
