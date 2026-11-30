-- Prove2me | solution 1 for GlobalTheory.SobolevBound.prod_ofFn_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:07.833099+00:00
-- url     : https://prove2.me/submissions/93e804fe-9e70-4202-8896-6cb95481dc33

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLeStatement
import Definitions.hex_1e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativePropertiesStatement
import Definitions.hex_8f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTranslateLeMultiplicityFundamentalStatement
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.SobolevBound
namespace GlobalTheory.SobolevBound
theorem _root_.solution {M : Type*} [Monoid M] : ∀ {m : ℕ} (g : Fin m → M) (a : Fin m),
    (∀ i, i ≠ a → g i = 1) → (List.ofFn g).prod = g a
  | 0, _, a, _ => a.elim0
  | m + 1, g, a, h => by
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases (fun h => ?_) (fun a h => ?_) a h
    · rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact h _ (Fin.succ_ne_zero i)
    · rw [h 0 (Fin.succ_ne_zero a).symm, one_mul]
      exact solution (fun i => g i.succ) a fun i hi => h _ fun e => hi (Fin.succ_injective _ e)
end GlobalTheory.SobolevBound
