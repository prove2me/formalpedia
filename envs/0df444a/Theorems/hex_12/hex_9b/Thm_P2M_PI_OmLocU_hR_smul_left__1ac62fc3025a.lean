-- Prove2me | Theorems.hex_12.hex_9b.Thm_P2M_PI_OmLocU_hR_smul_left__1ac62fc3025a
-- name    : P2M_PI_OmLocU_hR_smul_left__1ac62fc3025a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:54.55895+00:00
-- url     : https://prove2.me/theorems/129b855f-9e75-5b08-98ef-c6e97cd87fd4
-- title:
--   P2 M PI Om Loc U h R smul left  1ac62fc3025a: P2 M PI Om Loc U h R smul left  1ac62fc3025a
-- statement:
--   The P2 M PI Om Loc U h R smul left  1ac62fc3025a construction uses the P2 M PI Om Loc U h R smul left  1ac62fc3025a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/HRSumSmulRight.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/HRSumSmulRight.lean#L57-L61

import Mathlib
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Definitions.hex_d6.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRSumSmulRight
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))

theorem P2M_PI_OmLocU_hR_smul_left__1ac62fc3025a (c : Fv F v ⊗[F] E) (x y : Fin n → Fv F v ⊗[F] E) :
    hR (Fv F v) σ J (c • x) y = sigR (Fv F v) σ c * hR (Fv F v) σ J x y := by sorry

alias «PI».«OmLocU».«hR_smul_left'» := P2M_PI_OmLocU_hR_smul_left__1ac62fc3025a
