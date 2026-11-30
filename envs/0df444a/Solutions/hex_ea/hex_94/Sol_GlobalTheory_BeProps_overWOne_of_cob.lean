-- Prove2me | solution 1 for GlobalTheory.BeProps.overWOne_of_cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:26:41.023974+00:00
-- url     : https://prove2.me/submissions/771cd670-ad06-4217-bc83-691053d9657b

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Theorems.hex_20.hex_a0.Thm_GlobalTheory_BeProps_mem_Wint
import Theorems.hex_00.hex_58.Thm_GlobalTheory_BeProps_expMv_eq_subst
import Theorems.hex_1f.hex_93.Thm_GlobalTheory_BeProps_constantCoeff_expMv
import Theorems.hex_7c.hex_47.Thm_GlobalTheory_BeProps_subst_psubst
import Theorems.hex_9f.hex_21.Thm_GlobalTheory_BeProps_integralW_rename
import Theorems.hex_5d.hex_e9.Thm_GlobalTheory_BeProps_hasSubst_jet
import Theorems.hex_53.hex_26.Thm_GlobalTheory_BeProps_hasSubst_side
import Theorems.hex_fe.hex_ec.Thm_GlobalTheory_BeProps_subst_jet_subst
import Theorems.hex_10.hex_96.Thm_GlobalTheory_BeProps_cc_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeProps
open MvPowerSeries GlobalTheory.ThStr Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BeProps
theorem _root_.solution {be : MvPowerSeries (ZMod d) ℂ_[l]} (hbe : constantCoeff be = 0)
    {a₁ a₂ a₃ : ZMod d → MvPowerSeries (ZMod d × Fin 2) ℂ_[l]} {b₁ b₂ b₃ : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l]}
    (ha₁ : ∀ s, constantCoeff (a₁ s) = 0) (ha₂ : ∀ s, constantCoeff (a₂ s) = 0) (ha₃ : ∀ s, constantCoeff (a₃ s) = 0)
    (hb₁ : ∀ s, constantCoeff (b₁ s) = 0) (hb₂ : ∀ s, constantCoeff (b₂ s) = 0) (hb₃ : ∀ s, constantCoeff (b₃ s) = 0)
    (h₁ : ∀ s, subst (jetLogG l d (β := Fin 2)) (a₁ s) = rename (sideEmb d) (b₁ s))
    (h₂ : ∀ s, subst (jetLogG l d (β := Fin 2)) (a₂ s) = rename (sideEmb d) (b₂ s))
    (h₃ : ∀ s, subst (jetLogG l d (β := Fin 2)) (a₃ s) = rename (sideEmb d) (b₃ s))
    (hF : IntegralW (expMv (subst b₁ be - subst b₂ be - subst b₃ be))) :
    product_zeroth_first_parts.OverWOne l (subst (jetLogG l d (β := Fin 2)) (product_zeroth_first_parts.expS ℂ_[l] (subst a₁ be - subst a₂ be - subst a₃ be))) := by
  have hA : constantCoeff (subst a₁ be - subst a₂ be - subst a₃ be) = 0 := by
    rw [map_sub, map_sub, cc_subst hbe ha₁, cc_subst hbe ha₂, cc_subst hbe ha₃, sub_zero, sub_zero]
  have hB : constantCoeff (subst b₁ be - subst b₂ be - subst b₃ be) = 0 := by
    rw [map_sub, map_sub, cc_subst hbe hb₁, cc_subst hbe hb₂, cc_subst hbe hb₃, sub_zero, sub_zero]
  have e1 : subst (jetLogG l d (β := Fin 2)) (subst a₁ be - subst a₂ be - subst a₃ be) =
      rename (sideEmb d) (subst b₁ be - subst b₂ be - subst b₃ be) := by
    rw [subst_sub hasSubst_jet, subst_sub hasSubst_jet, map_sub, map_sub, subst_jet_subst be ha₁ hb₁ h₁,
      subst_jet_subst be ha₂ hb₂ h₂, subst_jet_subst be ha₃ hb₃ h₃]
  have e2 : subst (jetLogG l d (β := Fin 2)) (product_zeroth_first_parts.expS ℂ_[l] (subst a₁ be - subst a₂ be - subst a₃ be)) =
      rename (sideEmb d) (expMv (subst b₁ be - subst b₂ be - subst b₃ be)) := by
    rw [product_zeroth_first_parts.expS, subst_psubst hasSubst_jet hA, e1, rename_eq_subst, ← subst_psubst hasSubst_side hB,
      ← expMv_eq_subst hB, ← rename_eq_subst]
  rw [e2]
  refine ⟨fun m => mem_Wint (integralW_rename hF m), ?_⟩
  rw [constantCoeff_rename]
  exact constantCoeff_expMv hB
end GlobalTheory.BeProps
