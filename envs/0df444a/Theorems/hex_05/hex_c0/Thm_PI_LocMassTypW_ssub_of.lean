-- Prove2me | Theorems.hex_05.hex_c0.Thm_PI_LocMassTypW_ssub_of
-- name    : PI.LocMassTypW.ssub_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:45:30.701871+00:00
-- url     : https://prove2.me/theorems/05c009f9-1ea4-450b-b0c5-3fd4b02990dc
-- title:
--   Loc Mass Typ W: ssub of
-- statement:
--   The Loc Mass Typ W construction uses the ssub of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L116-L125

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}

theorem PI.LocMassTypW.ssub_of {r : ℕ} (P : Frame E n r) {s : HA (Fv F v) σ J} {u : UIdx r → Fv F v ⊗[F] E}
    (hs : ∀ b, lin (Fv F v) σ J s (ratV (F := F) (Fv F v) (F0 P b)) =
      ∑ a, uMat v u a b • ratV (F := F) (Fv F v) (F0 P a)) : s ∈ Ssub (Fv F v) σ J P := by sorry
