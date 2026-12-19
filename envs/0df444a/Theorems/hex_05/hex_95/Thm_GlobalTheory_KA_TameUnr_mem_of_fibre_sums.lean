-- Prove2me | Theorems.hex_05.hex_95.Thm_GlobalTheory_KA_TameUnr_mem_of_fibre_sums
-- name    : GlobalTheory.KA.TameUnr.mem_of_fibre_sums
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:15:29.016271+00:00
-- url     : https://prove2.me/theorems/0595960f-b56f-5e03-bd8a-128ba9c5d80a
-- title:
--   Tame Unr: mem of fibre sums
-- statement:
--   The Tame Unr construction uses the mem of fibre sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L15-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L15-L75

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Definitions.hex_17.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameShapiroSystemLimitUnramifiedAwayFromL
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.TameUnr
open GlobalTheory.KA.UnivNorm

theorem GlobalTheory.KA.TameUnr.mem_of_fibre_sums {l : ℕ} [Fact l.Prime] {X : ℕ → Type} [∀ r, Group (X r)] [∀ r, Fintype (X r)] (u : ∀ r, X r) (M : ℕ)
    (hu : ∀ k : ℕ, ∃ r, l ^ k ∣ orderOf (u r ^ M)) (Wo : Submodule (Qbar l) (Fin 2 → Qbar l))
    (T : Matrix (Fin 2) (Fin 2) (Qbar l)) (hT : ∀ w ∈ Wo, T *ᵥ w ∈ Wo) (b : Fin 2 → Qbar l)
    (a : ∀ r, X r → Fin 2 → Qbar l) (F : ∀ r, X r → Prop) [∀ r, DecidablePred (F r)]
    (hF : ∀ r z, F r (z * u r ^ M) ↔ F r z) (ha : ∀ r z i, ‖a r z i‖ ≤ 1)
    (hrel : ∀ r z, a r (z * u r) - T *ᵥ a r z ∈ Wo) (hb : ∀ r, b - ∑ z, (if F r z then a r z else 0) ∈ Wo) : b ∈ Wo := by sorry
