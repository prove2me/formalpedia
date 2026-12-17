-- Prove2me | Theorems.hex_30.hex_01.Thm_UpperTheory_Gal_Spc_oTerm_inv_of_comm
-- name    : UpperTheory.Gal.Spc.oTerm_inv_of_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:57:12.451634+00:00
-- url     : https://prove2.me/theorems/30011f1a-ed87-5df1-a199-d8d58dd27b4a
-- title:
--   Spc: o Term inv of comm
-- statement:
--   The Spc construction uses the o Term inv of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/OrbZero.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/OrbZero.lean#L40-L46

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Definitions.hex_4a.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_OrbZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open MeasureTheory Matrix Polynomial GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open Formalism.UG (Hecke)
open scoped TensorProduct Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Spc
variable {A B : Type} [Group A] [Group B]

theorem UpperTheory.Gal.Spc.oTerm_inv_of_comm (K C : Subgroup A) (δ : A) (f : A → ℂ)
    (hf : ∀ k ∈ K, ∀ y, f (k⁻¹ * y * MonoidHom.id A k) = f y)
    (hT : ∀ a ∈ twCent (MonoidHom.id A) δ, ∀ b ∈ twCent (MonoidHom.id A) δ, a * b = b * a)
    {t k : A} (ht : t ∈ twCent (MonoidHom.id A) δ) (hk : k ∈ K) (x : A) :
    oTerm (MonoidHom.id A) K C δ f (t * x * k) = oTerm (MonoidHom.id A) K C δ f x := by sorry
