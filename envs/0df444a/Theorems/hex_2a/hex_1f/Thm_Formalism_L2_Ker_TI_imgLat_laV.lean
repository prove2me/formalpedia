-- Prove2me | Theorems.hex_2a.hex_1f.Thm_Formalism_L2_Ker_TI_imgLat_laV
-- name    : Formalism.L2.Ker.TI.imgLat_laV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:25:41.993569+00:00
-- url     : https://prove2.me/theorems/2a1f0b5c-6451-5512-a614-6f8c79a20271
-- title:
--   TI: img Lat la V
-- statement:
--   The TI construction uses the img Lat la V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MLConjTranspose.lean#L178-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MLConjTranspose.lean#L178-L195

import Mathlib
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
import Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open Formalism.L2.Th1.H (IsIsom imgLat)
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem Formalism.L2.Ker.TI.imgLat_laV (γ : UF X.E a) (γ' : UF X.E b) (M M' : Submodule (𝓞 X.E) (HomE X.E a b))
    (h : ∀ y, y ∈ M' ↔ γ'.1.symm.toLinearMap ∘ₗ y ∘ₗ γ.1.toLinearMap ∈ M) :
    imgLat (RV A γ γ' : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (laV (X.embC A.σ₀) A.δ M) = laV (X.embC A.σ₀) A.δ M' := by sorry
