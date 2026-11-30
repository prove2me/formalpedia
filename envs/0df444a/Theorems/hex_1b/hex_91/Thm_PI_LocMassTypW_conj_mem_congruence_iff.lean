-- Prove2me | Theorems.hex_1b.hex_91.Thm_PI_LocMassTypW_conj_mem_congruence_iff
-- name    : PI.LocMassTypW.conj_mem_congruence_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:46:03.007128+00:00
-- url     : https://prove2.me/theorems/1b912a5f-35b7-5a81-9cc3-ba9e1b0a5342
-- title:
--   Loc Mass Typ W: conj mem congruence iff
-- statement:
--   The Loc Mass Typ W construction uses the conj mem congruence iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L117-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L117-L133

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

theorem PI.LocMassTypW.conj_mem_congruence_iff {g : ℕ} {r : ℕ} {P P' : Frame E n r} {κ : HA (Fv F v) σ J}
    (hκ : κ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v)
    (hc : CongL (Λ := Λ) g (ratTup (F := F) (Fv F v) (F0 P)) (κ • ratTup (F := F) (Fv F v) (F0 P')))
    {h : HA (Fv F v) σ J} (hh : h • ratTup (F := F) (Fv F v) (F0 P') = ratTup (F := F) (Fv F v) (F0 P')) :
    κ * h * κ⁻¹ ∈ K1 σ J v Λ g P ↔ h ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v := by sorry
