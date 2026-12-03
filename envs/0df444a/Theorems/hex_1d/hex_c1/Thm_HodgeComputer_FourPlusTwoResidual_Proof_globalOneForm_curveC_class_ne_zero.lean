-- Prove2me | Theorems.hex_1d.hex_c1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveC_class_ne_zero
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_class_ne_zero
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:02:19.648966+00:00
-- url     : https://prove2.me/theorems/1dc1a609-a446-5f3b-a28b-2684000010ad
-- title:
--   HodgeComputer lemma: globalOneForm curveC class ne zero
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_class_ne_zero` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_e9.hex_1d.Def_HodgeComputerFPT_GlobalOneForm_CurveCClass

open FptNormContactSeed FptNormContactMap FptGlobalOneForm CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_class_ne_zero (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (hω₀ : ω₀ ≠ 0) :
    curveC_global_oneForm_class hC ω₀ ωInf hglue ≠ 0 := by
  sorry
