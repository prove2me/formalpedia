-- Prove2me | solution 1 for GlobalTheory.LevFrame.exists_pow_intAtA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:32:21.591718+00:00
-- url     : https://prove2.me/submissions/a5748a03-6c90-406e-bebd-d91b06c0ef19

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Theorems.hex_51.hex_51.Thm_GlobalTheory_LevFrame_exists_coprime_dvd
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_LevFrame_natCast_notMem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_e1.hex_d0.Thm_GlobalTheory_PlaceDatum_exists_den_adele
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d4.hex_e2.Thm_PI_TwistedEisensteinNonvanishing_W_NTA_natCast_notMem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop GlobalTheory.TopStep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevFrame
open Matrix GlobalTheory.CplPt
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LevFrame
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (hn : 1 ≤ n) (b : E ⊗[F] FiniteAdeleRing (𝓞 F) F) :
    ∃ m : ℕ, IntAtA (F := F) P (iA F E (((qOf P : ℕ) : E) ^ n) ^ m * b) := by
  obtain ⟨N, hN, hNb⟩ := GlobalTheory.PlaceDatum.exists_den_adele (F := F) (E := E) b
  obtain ⟨s, e, hs, hd⟩ := exists_coprime_dvd (qOf P) N hN
  have hd' : N ∣ s * qOf P ^ (n * e) := by
    refine hd.trans (Nat.mul_dvd_mul_left s (Nat.pow_dvd_pow _ ?_))
    calc e = 1 * e := (one_mul e).symm
      _ ≤ n * e := Nat.mul_le_mul_right e hn
  obtain ⟨t, ht⟩ := hd'
  refine ⟨e, (s : 𝓞 E), natCast_notMem P s hs, ?_⟩
  have e1 : iA F E (algebraMap (𝓞 E) E ((s : ℕ) : 𝓞 E)) * (iA F E (((qOf P : ℕ) : E) ^ n) ^ e * b) =
      (t : E ⊗[F] FiniteAdeleRing (𝓞 F) F) * ((N : E ⊗[F] FiniteAdeleRing (𝓞 F) F) * b) := by
    have h2 : iA F E (algebraMap (𝓞 E) E ((s : ℕ) : 𝓞 E)) * iA F E (((qOf P : ℕ) : E) ^ n) ^ e =
        ((s * qOf P ^ (n * e) : ℕ) : E ⊗[F] FiniteAdeleRing (𝓞 F) F) := by
      rw [map_natCast, map_natCast, ← map_pow, ← pow_mul, map_pow, map_natCast]
      push_cast
      ring
    rw [← mul_assoc, h2, ht]
    push_cast
    ring
  rw [e1]
  exact mul_mem (natCast_mem _ t) hNb
end GlobalTheory.LevFrame
