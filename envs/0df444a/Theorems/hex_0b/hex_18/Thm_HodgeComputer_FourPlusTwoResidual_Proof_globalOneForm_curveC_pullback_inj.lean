-- Prove2me | Theorems.hex_0b.hex_18.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveC_pullback_inj
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_pullback_inj
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T18:54:54.464689+00:00
-- url     : https://prove2.me/theorems/0b187c4d-7d2e-55fc-bba3-b3b561d757a0
-- title:
--   HodgeComputer lemma: globalOneForm curveC pullback inj
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_pullback_inj` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_87.hex_62.Def_HodgeComputerFPT_GlobalOneForm_CurveCDeRham

open FptNormContactSeed FptNormContactMap FptGlobalOneForm CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_pullback_inj
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme)) :
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    Function.Injective (HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι)
      (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1) := by
  sorry
