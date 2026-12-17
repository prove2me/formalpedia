-- Prove2me | solution 1 for GlobalTheory.T.unramified_factor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:47:10.035483+00:00
-- url     : https://prove2.me/submissions/abc4642e-d33d-4c23-9540-a90ee68c0072

import Mathlib
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorNeZero
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_54.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinVac
import Definitions.hex_d6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorNeZeroStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_62.hex_41.Thm_GlobalTheory_UnrEuler_unrFac_nu_nat_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (B : Base F E)
    (X : Chars F E) (a a' : ℕ), X.IsGood B a a' → ∀ (𝔞 : FractionalIdeal (𝓞 E)⁰ E) (k : ℕ), 1 ≤ k → ∀ v, v ∉ X.T →
      unrFac X.ν 𝔞 (k : ℂ) v ≠ 0 := by
  first | exact @GlobalTheory.UnrEuler.unrFac_nu_nat_ne_zero | exact GlobalTheory.UnrEuler.unrFac_nu_nat_ne_zero | (intros; apply GlobalTheory.UnrEuler.unrFac_nu_nat_ne_zero <;> assumption)
end _root_.GlobalTheory.T
