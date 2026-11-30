-- Prove2me | Theorems.hex_3b.hex_0b.Thm_P2M_PI_OmLocU_Red_sc_eq__56fb49253d7f
-- name    : P2M_PI_OmLocU_Red_sc_eq__56fb49253d7f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:17.770141+00:00
-- url     : https://prove2.me/theorems/3b0bdb52-06f3-5703-8276-dc8980b37ac5
-- title:
--   P2 M PI Om Loc U Red sc eq  56fb49253d7f: P2 M PI Om Loc U Red sc eq  56fb49253d7f
-- statement:
--   The P2 M PI Om Loc U Red sc eq  56fb49253d7f construction uses the P2 M PI Om Loc U Red sc eq  56fb49253d7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/ResAlgOfTheta.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/ResAlgOfTheta.lean#L30-L30

import Mathlib
import Definitions.hex_6b.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_QSplitHolds
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Definitions.hex_07.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntRes
import Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
import Definitions.hex_c3.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfTheta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_PI_OmLocU_Red_sc_eq__56fb49253d7f (c : Fv F v) : sc (E := E) v c = algebraMap (Fv F v) (Fv F v ⊗[F] E) c := by sorry

alias «PI».«OmLocU».«Red».«sc_eq'» := P2M_PI_OmLocU_Red_sc_eq__56fb49253d7f
