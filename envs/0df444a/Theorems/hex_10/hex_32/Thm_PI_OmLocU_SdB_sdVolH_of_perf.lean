-- Prove2me | Theorems.hex_10.hex_32.Thm_PI_OmLocU_SdB_sdVolH_of_perf
-- name    : PI.OmLocU.SdB.sdVolH_of_perf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:53.482474+00:00
-- url     : https://prove2.me/theorems/1032bd97-e313-5f71-a54e-895fcc65f5be
-- title:
--   Sd B: sd Vol H of perf
-- statement:
--   The Sd B construction uses the sd Vol H of perf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SdVolHOfPerf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SdVolHOfPerf.lean#L22-L23

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_41.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolWOfCond
import Definitions.hex_42.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolHOfPerf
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmLocU.SdB.sdVolH_of_perf (a : ℕ) (hP : TrPerf σ J ψ v) : SdVolH σ J ψ v a := by sorry
