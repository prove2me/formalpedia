-- Prove2me | Theorems.hex_36.hex_55.Thm_Formalism_L2_Ker_TI_isIsom_RV
-- name    : Formalism.L2.Ker.TI.isIsom_RV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:25:37.270486+00:00
-- url     : https://prove2.me/theorems/36550732-8906-51ba-856a-799910dc25f8
-- title:
--   TI: is Isom RV
-- statement:
--   The TI construction uses the is Isom RV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MLConjTranspose.lean#L148-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MLConjTranspose.lean#L148-L171

import Mathlib
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
import Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst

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

theorem Formalism.L2.Ker.TI.isIsom_RV (hst : ∀ τ x, X.embC A.σ₀ τ (star x) = star (X.embC A.σ₀ τ x)) (γ : UF X.E a) (γ' : UF X.E b) :
    IsIsom (HV A.sc) (HV A.sc) (RV A γ γ' : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) := by sorry
