-- Prove2me | Theorems.hex_26.hex_c2.Thm_PI_OmLocU_rem_mem
-- name    : PI.OmLocU.rem_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:07.450283+00:00
-- url     : https://prove2.me/theorems/26c2de0d-9182-5a45-85a5-ce67a8f078d1
-- title:
--   Om Loc U: rem mem
-- statement:
--   The Om Loc U construction uses the rem mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L144-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L144-L172

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))

theorem PI.OmLocU.rem_mem (hSD : IsSDLoc σ J v Λ) (ϖ : Fv F v) (h0 : ϖ ≠ 0)
    (hint : ϖ ∈ v.adicCompletionIntegers F) {a k : ℕ} {Z W : TupV (E := E) v n a}
    (hZ : Z ∈ lamN v Λ ϖ a 0) (hW : W ∈ lamN v Λ ϖ a k) (z : HermR (Fv F v) σ a)
    (hz : (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) = crossM σ J Z W + gramR (Fv F v) σ J W) :
    z ∈ hN σ v ϖ a (k + 1) := by sorry
