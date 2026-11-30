-- Prove2me | solution 1 for PI.OmLocU.countU_of_idxV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:30.708007+00:00
-- url     : https://prove2.me/submissions/6133e62b-a7d7-434b-b092-ffd3faa82b51

import Mathlib
import Definitions.hex_cd.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfOpen
import Definitions.hex_60.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfIdxV
import Theorems.hex_f3.hex_3f.Thm_PI_OmLocU_idxU_of
import Theorems.hex_19.hex_2d.Thm_PI_OmLocU_countU_of_open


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
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a) (hO : LamOpen v Λ a)
    (hI : IdxV σ J ψ v Λ a Y) (hR : RedU σ J ψ v Λ a Y) : CountU σ J ψ v Λ a Y :=
  countU_of_open σ J ψ v Λ a Y hO (idxU_of σ J ψ v Λ a Y hI) hR
end PI.OmLocU
