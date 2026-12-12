-- Prove2me | solution 1 for GlobalTheory.FrameMove.mem_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:11:04.80931+00:00
-- url     : https://prove2.me/submissions/15a2ed85-2da7-4734-9d9f-3f7d5633098b

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_0a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFramesMulAdeleAtBadPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameMove
namespace GlobalTheory.FrameMove
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (d : ℕ)
    (k : Sp E n ≃ₗ[E] Sp E n) (hk : ∀ x ∈ stdAt E n P, ((qOf P ^ d : ℕ) : E)⁻¹ • (k x - x) ∈ stdAt E n P)
    (x : Sp E n) (hx : x ∈ stdAt E n P) : k x ∈ stdAt E n P := by
  have hq : qOf P ≠ 0 := fun h0 => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  have hc : ((qOf P ^ d : ℕ) : E) ≠ 0 := by exact_mod_cast pow_ne_zero d hq
  have e : k x = x + (qOf P ^ d) • (((qOf P ^ d : ℕ) : E)⁻¹ • (k x - x)) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]
  rw [e]
  exact add_mem hx (nsmul_mem (hk x hx) _)
end GlobalTheory.FrameMove
