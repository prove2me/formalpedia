-- Prove2me | Theorems.hex_0b.hex_7b.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_bound_one
-- name    : Formalism.L2.SG.Pf.admitted.SkewDerivative.bound_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:50:32.681816+00:00
-- url     : https://prove2.me/theorems/0b7b02e7-ad3a-4a80-9f5d-cad4f8fd9e27
-- title:
--   Skew Derivative: bound one
-- statement:
--   The Skew Derivative construction uses the bound one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/OneParamHasDerivAt.lean#L331-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/OneParamHasDerivAt.lean#L331-L335

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.SkewDerivative
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : IsURepOn (UJset ε) σ)
  (p : Fin n × Fin n) (hp : ε p.1 = ε p.2)
include hσ hp

theorem Formalism.L2.SG.Pf.admitted.SkewDerivative.bound_one (S : Submodule ℂ H) (hfd : FiniteDimensional ℂ S) (hst : IsKStableOn ε σ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ isoK ε σ S, ‖dS σ (gen ε p) v‖ ≤ C * ‖v‖ := by sorry
