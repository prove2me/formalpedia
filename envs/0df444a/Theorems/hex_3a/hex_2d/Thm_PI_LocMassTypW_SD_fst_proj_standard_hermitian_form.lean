-- Prove2me | Theorems.hex_3a.hex_2d.Thm_PI_LocMassTypW_SD_fst_proj_standard_hermitian_form
-- name    : PI.LocMassTypW.SD.fst_proj_standard_hermitian_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:22:35.510253+00:00
-- url     : https://prove2.me/theorems/3a2de03d-3dcc-5a8a-b02c-c50cd492826e
-- title:
--   SD: fst proj standard hermitian form
-- statement:
--   The SD construction uses the fst proj standard hermitian form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L122-L124

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)

theorem PI.LocMassTypW.SD.fst_proj_standard_hermitian_form {n : ℕ} (x y : Fin n → Fv F v ⊗[F] E) :
    D.π₁ (stdH σ x y) = (fun i => D.π₂ (x i)) ⬝ᵥ (fun i => D.π₁ (y i)) := by sorry
