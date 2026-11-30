-- Prove2me | Theorems.hex_31.hex_fa.Thm_P2M_PI_LocMassTypW_kv_mul__a87a3f429537
-- name    : P2M_PI_LocMassTypW_kv_mul__a87a3f429537
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:40.075318+00:00
-- url     : https://prove2.me/theorems/31fac3d6-a01e-5807-8c4f-7a81ba667a51
-- title:
--   P2 M PI Loc Mass Typ W kv mul  a87a3f429537: P2 M PI Loc Mass Typ W kv mul  a87a3f429537
-- statement:
--   The P2 M PI Loc Mass Typ W kv mul  a87a3f429537 construction uses the P2 M PI Loc Mass Typ W kv mul  a87a3f429537 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L55-L57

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

theorem P2M_PI_LocMassTypW_kv_mul__a87a3f429537 {a b : HA (Fv F v) σ J} (ha : a ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v)
    (hb : b ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v) : a * b ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v := by sorry

alias «PI».«LocMassTypW».«kv_mul'» := P2M_PI_LocMassTypW_kv_mul__a87a3f429537
