-- Prove2me | Theorems.hex_20.hex_0c.Thm_GlobalTheory_UnitriSection_lin_mkHA
-- name    : GlobalTheory.UnitriSection.lin_mkHA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:02:12.767217+00:00
-- url     : https://prove2.me/theorems/200c2b74-a0f3-5199-9f43-5a1f4654cdb2
-- title:
--   Unitri Section: lin mk HA
-- statement:
--   The Unitri Section construction uses the lin mk HA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L357-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L357-L359

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {R σ J}

theorem GlobalTheory.UnitriSection.lin_mkHA (hdet : IsUnit (JR (F := F) R J).det) (M : Matrix (Fin n) (Fin n) (R ⊗[F] E))
    (hM : Formalism.UG.cT (sigR R σ) M * JR (F := F) R J * M = JR (F := F) R J) (w : Fin n → R ⊗[F] E) :
    lin R σ J (mkHA hdet M hM) w = M *ᵥ w := by sorry
