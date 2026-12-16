-- Prove2me | solution 1 for GlobalTheory.RSLocalPart.NE_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:32:15.483392+00:00
-- url     : https://prove2.me/submissions/60cced88-0ca8-429f-a98c-13c7184de1d1

import Mathlib
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CellDec GlobalTheory.RSTheta GlobalTheory.ThetaPoisson
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
open scoped ComplexConjugate nonZeroDivisors ENNReal Pointwise ComplexOrder
open GlobalTheory GlobalTheory.RSLocalPart
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.RSLocalPart
theorem _root_.solution {γ : GA E a} (hγ : γ ∈ NE E a) : γ ∈ NA E a := by
  obtain ⟨δ, hδ, rfl⟩ := hγ
  obtain ⟨h1, h2⟩ := (GlobalTheory.SmGL.mem_unipB E).1 hδ
  refine (GlobalTheory.SmGL.mem_unipB _).2 ⟨fun i j hij => ?_, fun i => ?_⟩
  · change algebraMap E (Ad E) (δ.val i j) = 0
    rw [h1 i j hij, map_zero]
  · change algebraMap E (Ad E) (δ.val i i) = 1
    rw [h2 i, map_one]
end GlobalTheory.RSLocalPart
