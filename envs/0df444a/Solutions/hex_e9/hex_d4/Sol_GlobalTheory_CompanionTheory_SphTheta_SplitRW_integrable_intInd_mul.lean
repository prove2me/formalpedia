-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitRW.integrable_intInd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:35.51703+00:00
-- url     : https://prove2.me/submissions/17d53e3f-9d22-4b57-b97c-49a108921eee

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_47.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultHaarConstToRealNeZero
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Theorems.hex_af.hex_00.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_intInd_eq_indicator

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}
namespace GlobalTheory.CompanionTheory.SphTheta.SplitRW
theorem _root_.solution {D : F} (hD : D ≠ 0) :
    Integrable (fun p : F => intInd (p * D)) (haarIntegers F) := by
  have hc : IsCompact ((fun p : F => p * D) ⁻¹' (valBall F 0 : Set F)) :=
    (Homeomorph.mulRight₀ D hD).isCompact_preimage.2 (isCompact_valBall 0)
  have e : (fun p : F => intInd (p * D)) =
      ((fun p : F => p * D) ⁻¹' (valBall F 0 : Set F)).indicator (fun _ => (1 : ℂ)) := by
    funext p
    rw [intInd_eq_indicator]
    rfl
  rw [e]
  exact (integrable_indicator_iff hc.measurableSet).2 (integrableOn_const hc.measure_lt_top.ne)
end GlobalTheory.CompanionTheory.SphTheta.SplitRW
