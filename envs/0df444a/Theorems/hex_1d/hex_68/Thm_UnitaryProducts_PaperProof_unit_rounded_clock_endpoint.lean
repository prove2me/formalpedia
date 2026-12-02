-- Prove2me | Theorems.hex_1d.hex_68.Thm_UnitaryProducts_PaperProof_unit_rounded_clock_endpoint
-- name    : UnitaryProducts.PaperProof.unit_rounded_clock_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:25.985893+00:00
-- url     : https://prove2.me/theorems/1d681dc3-8d1f-5e04-b012-4bba4ea98b6c
-- title:
--   Paper Proof: unit rounded clock endpoint
-- statement:
--   Equation (2.5), `eq:rounded`, at the paper's unit steps on `[0,T]`.
--   The general-duration identity is an internal ingredient of this specialization.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitRounded.lean#L28-L46
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitRounded.lean#L28-L46

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.unit_rounded_clock_endpoint {d : ℕ} (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hH : UnitaryProducts.Paper.IsTimeDepHamiltonian H)
    (T : ℕ) (hT : 1 ≤ T) (V : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hV : UnitaryProducts.Paper.IsEvolution
      (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) V 0 T) :
    V T = UnitaryProducts.evol (H 1) (1 / 2) *
      (UnitaryProducts.Paper.unitProduct H T).1 *
        UnitaryProducts.evol (H 0) (-(1 / 2)) := by sorry
