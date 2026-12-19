-- Prove2me | Theorems.hex_20.hex_25.Thm_UpperTheory_V_Sd_Tw_hecke
-- name    : UpperTheory.V.Sd.Tw.hecke
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:53:17.288592+00:00
-- url     : https://prove2.me/theorems/2025cf03-3dba-5e12-9ec1-5dc5bea307df
-- title:
--   Tw: hecke
-- statement:
--   The Tw construction uses the hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/TorsionOrderFrobenius/ContinuousKap.lean#L182-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/TorsionOrderFrobenius/ContinuousKap.lean#L182-L299

import Definitions.hex_1e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_RedUnique
import Definitions.hex_92.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_NotDvdTorsionOrder
import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c3.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_ContinuousKap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal UpperTheory.V.Base

theorem UpperTheory.V.Sd.Tw.hecke :
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], Module.finrank ℚ K = 2 → ∀ (l : ℕ), l.Prime → l ≠ 2 →
        ¬ (l : ℤ) ∣ discr K → ∀ (N : ℕ), 3 ≤ N → ∀ (χ : (ZMod N)ˣ →* ℂˣ), χ ^ 2 = 1 → χ (-1) = -1 →
        ∃ (Y : HChar K) (a : (K →+* ℂ) → ℤ) (τ : K →+* ℂ), Y.IsAlg a ∧ a τ = -1 ∧ a (ComplexEmbedding.conjugate τ) = 0 ∧
          (∀ v : HeightOneSpectrum (𝓞 K), (N : 𝓞 K) ∉ v.asIdeal → Y.UnrAt v) ∧
          (∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ ∀ (v : HeightOneSpectrum (𝓞 K)) x, IsUnitAt v x → Y.loc v x ^ m = 1) ∧
          ∀ (p : ℕ) (h : p.Coprime N) (w : HeightOneSpectrum (𝓞 K)), w.asIdeal = Ideal.span {(p : 𝓞 K)} →
            ((Y.val w : ℂˣ) : ℂ) = (p : ℂ) * (((χ (ZMod.unitOfCoprime p h))⁻¹ : ℂˣ) : ℂ) := by sorry
