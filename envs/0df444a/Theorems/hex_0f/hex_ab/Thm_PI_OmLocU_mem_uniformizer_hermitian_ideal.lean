-- Prove2me | Theorems.hex_0f.hex_ab.Thm_PI_OmLocU_mem_uniformizer_hermitian_ideal
-- name    : PI.OmLocU.mem_uniformizer_hermitian_ideal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:36:12.577051+00:00
-- url     : https://prove2.me/theorems/0fabaf29-981d-54da-9946-f23ebe7277e3
-- title:
--   Om Loc U: mem uniformizer hermitian ideal
-- statement:
--   The Om Loc U construction uses the mem uniformizer hermitian ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/MemUniformizerHermitianIdeal.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/MemUniformizerHermitianIdeal.lean#L26-L42

import Mathlib
import Definitions.hex_c4.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnifExHolds
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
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
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmLocU.mem_uniformizer_hermitian_ideal (ϖ : Fv F v) (h0 : ϖ ≠ 0) (a : ℕ) (z : HermR (Fv F v) σ a) :
    z ∈ hN σ v ϖ a 0 ↔ ∀ i j, (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) i j ∈ PO (E := E) v ϖ := by sorry
