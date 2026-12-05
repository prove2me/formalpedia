-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.cptPart_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:27.425414+00:00
-- url     : https://prove2.me/submissions/8b61c180-1a06-49f4-ad18-9af329aad88f

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_13.hex_1f.Thm_GlobalTheory_BCT_KapMul_isCompact_zpowers_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
open Topology
variable {G₁ G₂ G : Type} [Group G₁] [Group G₂] [Group G] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [TopologicalSpace G]
theorem solution [T2Space G₁] [T2Space G₂] (T₁ : Subgroup G₁) (T₂ : Subgroup G₂) :
    cptPart (T₁.prod T₂) = (cptPart T₁).prod (cptPart T₂) := by
  unfold cptPart
  rw [← Subgroup.closure_prod]
  · congr 1
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_prod, isCompact_zpowers_prod, Subgroup.mem_prod]
    tauto
  · exact ⟨T₁.one_mem, by simp⟩
  · exact ⟨T₂.one_mem, by simp⟩
