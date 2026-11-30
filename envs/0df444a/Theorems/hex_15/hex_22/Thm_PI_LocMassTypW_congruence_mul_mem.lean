-- Prove2me | Theorems.hex_15.hex_22.Thm_PI_LocMassTypW_congruence_mul_mem
-- name    : PI.LocMassTypW.congruence_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:46:01.475159+00:00
-- url     : https://prove2.me/theorems/1522ac19-4a6d-52c2-80f9-45620ccf7d3d
-- title:
--   Loc Mass Typ W: congruence mul mem
-- statement:
--   The Loc Mass Typ W construction uses the congruence mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L95-L100

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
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
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {σ J v Λ}

theorem PI.LocMassTypW.congruence_mul_mem {g : ℕ} {r : ℕ} {P : Frame E n r} {a b : HA (Fv F v) σ J}
    (ha : a ∈ K1 σ J v Λ g P) (hb : b ∈ K1 σ J v Λ g P) : a * b ∈ K1 σ J v Λ g P := by sorry
