-- Prove2me | Theorems.hex_1a.hex_da.Thm_PI_OmLocU_mem_hN
-- name    : PI.OmLocU.mem_hN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:09:04.573491+00:00
-- url     : https://prove2.me/theorems/1adae059-e742-56d0-913d-0b0fc74453a7
-- title:
--   Om Loc U: mem h N
-- statement:
--   The Om Loc U construction uses the mem h N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L117-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L117-L142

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

theorem PI.OmLocU.mem_hN (ϖ : Fv F v) (h0 : ϖ ≠ 0) (a k : ℕ) (z : HermR (Fv F v) σ a) :
    z ∈ hN σ v ϖ a k ↔ ∀ i j, ∃ c ∈ OEv (E := E) v,
      (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) i j = sc (E := E) v (ϖ ^ (k + 1)) * c := by sorry
