-- Prove2me | solution 2 for PositivityTheory.Pf1.CLGD.K.CMDescent.res_mem_decompositionSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:18.025467+00:00
-- url     : https://prove2.me/submissions/2ac663ee-f445-412d-b8b8-d978aaad3a0f

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_d9.hex_d9.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_res_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
namespace PositivityTheory.Pf1.CLGD.K.CMDescent
theorem _root_.solution {σ : Ω ≃ₐ[E] Ω} {A : ValuationSubring Ω}
    (h : σ ∈ A.decompositionSubgroup E) : res F σ ∈ A.decompositionSubgroup F := by
  have h1 : σ • A = A := h
  show res F σ • A = A
  rw [res_smul, h1]
end PositivityTheory.Pf1.CLGD.K.CMDescent
