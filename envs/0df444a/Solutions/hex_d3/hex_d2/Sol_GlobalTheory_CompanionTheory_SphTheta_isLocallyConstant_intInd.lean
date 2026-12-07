-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.isLocallyConstant_intInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:20.52015+00:00
-- url     : https://prove2.me/submissions/a2e4543f-2a3e-4754-bbad-4af208d81a87

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Theorems.hex_38.hex_34.Thm_GlobalTheory_CompanionTheory_SphTheta_intInd_of_mem
import Theorems.hex_ac.hex_43.Thm_GlobalTheory_CompanionTheory_SphTheta_intInd_of_notMem
import Theorems.hex_47.hex_df.Thm_GroundTheory_LocalField_coe_valBall_zero
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphTheta
theorem _root_.solution : IsLocallyConstant (intInd : F → ℂ) := by
  have hO : IsOpen (𝒪[F] : Set F) := by
    rw [← coe_valBall_zero]; exact isOpen_valBall 0
  have hC : IsCompact (𝒪[F] : Set F) := by
    rw [← coe_valBall_zero]; exact isCompact_valBall 0
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ 𝒪[F]
  · filter_upwards [hO.mem_nhds hx] with y hy
    rw [intInd_of_mem hy, intInd_of_mem hx]
  · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [intInd_of_notMem hy, intInd_of_notMem hx]
end GlobalTheory.CompanionTheory.SphTheta
