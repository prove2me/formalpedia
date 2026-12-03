-- Prove2me | Theorems.hex_3d.hex_fc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_derivedBridge_trFunTK_of_cyclic_pi
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.derivedBridge_trFunTK_of_cyclic_pi
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:03:52.576052+00:00
-- url     : https://prove2.me/theorems/3dfccc56-937e-5399-90f5-16d1d5eb66a8
-- title:
--   HodgeComputer lemma: derivedBridge trFunTK of cyclic pi
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.derivedBridge_trFunTK_of_cyclic_pi` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_31.hex_65.Def_HodgeComputerFPT_DerivedBridge_Trace
import Definitions.hex_9b.hex_14.Def_HodgeComputerFPT_GysinBindP3_Public

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap
open FptGysinClass FptDerivedBridge

theorem HodgeComputer.FourPlusTwoResidual.Proof.derivedBridge_trFunTK_of_cyclic_pi
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (x : H_dR FptNormContactMap.sP3 ⟨FptGysinBindP3.p3StdCover⟩ 6) :
    trFunTK_of_cyclic trCyc
        (H_dR_pullback FptNormContactMap.piTK_comp_sP3 ⟨tkCover4⟩ ⟨FptGysinBindP3.p3StdCover⟩ 6 x) =
      trCyc (applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.piTK_comp_sP3 K FptSymbols.genericH genericH_isHomogeneous)
        ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩
        ⟨FptCyclicHomotopy.p3StdCover K⟩ 6
        (castH_dR hcK (by simpa using sP3_eq_cyclic_sP3) (Subsingleton.elim _ _) 6 x)) := by
  sorry
