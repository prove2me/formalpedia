-- Prove2me | Theorems.hex_2c.hex_27.Thm_P2M_PI_OmLocU_SdB_fix_int__e0bdc8485105
-- name    : P2M_PI_OmLocU_SdB_fix_int__e0bdc8485105
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:08.950132+00:00
-- url     : https://prove2.me/theorems/2c2762fb-6e74-5d05-86f3-62451be238b7
-- title:
--   P2 M PI Om Loc U Sd B fix int  e0bdc8485105: P2 M PI Om Loc U Sd B fix int  e0bdc8485105
-- statement:
--   The P2 M PI Om Loc U Sd B fix int  e0bdc8485105 construction uses the P2 M PI Om Loc U Sd B fix int  e0bdc8485105 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRSmulF.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRSmulF.lean#L51-L64

import Mathlib
import Definitions.hex_97.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HermitianBasisBelowSecond
import Definitions.hex_cb.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRSmulF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_PI_OmLocU_SdB_fix_int__e0bdc8485105 (hcm : IsCMExt F E σ) {t : Fv F v ⊗[F] E} (ht : t ∈ OEv (E := E) v)
    (hf : sigR (Fv F v) σ t = t) : ∃ r ∈ v.adicCompletionIntegers F, t = sc (E := E) v r := by sorry

alias «PI».«OmLocU».«SdB».«fix_int'» := P2M_PI_OmLocU_SdB_fix_int__e0bdc8485105
