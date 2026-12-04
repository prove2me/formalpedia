-- Prove2me | solution 1 for GlobalTheory.FrobIter.iterLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:18.637504+00:00
-- url     : https://prove2.me/submissions/3b80c990-5822-46fc-9c88-07ae293f39c7

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomialStatement
import Definitions.hex_94.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationLinearStatement
import Definitions.hex_f3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapInvariantDerivationFormalGroupLawIterateStatement
import Definitions.hex_b7.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMemStatement
import Definitions.hex_8c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationCongrStatement
import Definitions.hex_c9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffQuasiLogarithmIntegralLowDegreeStatement
import Definitions.hex_22.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffPIterateInvariantDerivationCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open GlobalTheory GlobalTheory.FrobIter
namespace GlobalTheory.FrobIter
theorem _root_.solution {R : Type} [CommRing R] {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (hμ : ∀ i, constantCoeff (μ i) = 0) (u : Fin d → R) (n : ℕ) (F : MvPowerSeries (Fin d) R) :
    iterLin hμ u n F = (invDer μ u)^[n] F := rfl
end GlobalTheory.FrobIter
