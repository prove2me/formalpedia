-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Desc.exists_isIntegral_pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:57:13.407084+00:00
-- url     : https://prove2.me/submissions/d2230440-513c-48ac-aa73-10e3672efecf

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_6f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIntegralSmallElementPowSmulStatement
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIntegralOrIsIntegralInvInFieldFactorStatement
import Definitions.hex_1a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemAdjoinGenStatement
import Definitions.hex_87.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStable
import Theorems.hex_36.hex_8c.Thm_GlobalTheory_T_exists_isIntegral_smallElement_pow_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial
namespace GlobalTheory.UnitLemma.Desc
theorem _root_.solution : ∀ (K : UQ) (B : InvAlg K) (a : K.O), K.Small a → ∀ x : B.A,
    ∃ k : ℕ, IsIntegral K.O ((al K a ^ k) • x) := GlobalTheory.T.exists_isIntegral_smallElement_pow_smul
end GlobalTheory.UnitLemma.Desc
