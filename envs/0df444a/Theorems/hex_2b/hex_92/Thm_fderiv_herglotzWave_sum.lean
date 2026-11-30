-- Prove2me | Theorems.hex_2b.hex_92.Thm_fderiv_herglotzWave_sum
-- name    : fderiv_herglotzWave_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:15.539379+00:00
-- url     : https://prove2.me/theorems/2b92f0a1-5a4d-5b17-990e-38086eb85665
-- title:
--   fderiv herglotz Wave sum: fderiv herglotz Wave sum
-- statement:
--   The fderiv herglotz Wave sum construction uses the fderiv herglotz Wave sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2158-L2167
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2158-L2167

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fderiv_herglotzWave_sum {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z w : ℂ) :
    fderiv ℝ (herglotzWave k (∑ i, c i • a i)) z w =
      ∑ i, c i * fderiv ℝ (herglotzWave k (a i)) z w := by sorry
