-- Prove2me | Theorems.hex_2f.hex_b3.Thm_IsBesselSol_sub_smul
-- name    : IsBesselSol.sub_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:44:10.19224+00:00
-- url     : https://prove2.me/theorems/2fb39571-c199-531e-bcbf-7d6600574e2c
-- title:
--   Is Bessel Sol: sub smul
-- statement:
--   The Is Bessel Sol construction uses the sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1409-L1418
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1409-L1418

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology

theorem IsBesselSol.sub_smul {k : ℝ} {n : ℤ} {R : ℝ} {f f' g g' : ℝ → ℂ}
    (hf : IsBesselSol k n R f f') (hg : IsBesselSol k n R g g') (c : ℂ) :
    IsBesselSol k n R (fun ρ => f ρ - c * g ρ) (fun ρ => f' ρ - c * g' ρ) := by sorry
