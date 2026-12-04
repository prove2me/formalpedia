-- Prove2me | solution 1 for GlobalTheory.KZ.ES.Ues.lev_sl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:45:03.837898+00:00
-- url     : https://prove2.me/submissions/f33bb114-f8c4-4af3-958a-f7d9cee6ae93

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OverAffineJLineComapSlGal
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceModularFunctionTowerLevelStatement
import Definitions.hex_1f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimesStatement
import Definitions.hex_c3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemGammaOfMul
import Definitions.hex_4a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDomGauss
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerFunctionUniformExceptionalPr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Ues
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.Ues
theorem _root_.solution {X : Tower Ω ε} {M : ℕ} {f : X.K} (hf : Lev X M f) (γ : SL(2, ℤ)) : Lev X M (X.sl (ofSL γ) f) := by
  intro δ hδ
  have e : γ * δ = (γ * δ * γ⁻¹) * γ := by group
  rw [← X.sl_mul, ← map_mul, e, map_mul, X.sl_mul,
    hf _ ((CongruenceSubgroup.Gamma_normal M).conj_mem δ hδ γ)]
end GlobalTheory.KZ.ES.Ues
