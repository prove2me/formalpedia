-- Prove2me | Theorems.hex_29.hex_ad.Thm_P2M_PI_OmLocU_UnN_hR_add_right__992c985833d9
-- name    : P2M_PI_OmLocU_UnN_hR_add_right__992c985833d9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:19.408522+00:00
-- url     : https://prove2.me/theorems/29add228-6fb7-4632-abe8-e45fb49d8b57
-- title:
--   P2 M PI Om Loc U Un N h R add right  992c985833d9: P2 M PI Om Loc U Un N h R add right  992c985833d9
-- statement:
--   The P2 M PI Om Loc U Un N h R add right  992c985833d9 construction uses the P2 M PI Om Loc U Un N h R add right  992c985833d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRAlgebraMap.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRAlgebraMap.lean#L44-L46

import Mathlib
import Definitions.hex_2b.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfNorm
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_UnN_hR_add_right__992c985833d9 (x y z : Fin n → Fv F v ⊗[F] E) :
    hR (Fv F v) σ J x (y + z) = hR (Fv F v) σ J x y + hR (Fv F v) σ J x z := by sorry

alias «PI».«OmLocU».«UnN».«hR_add_right'» := P2M_PI_OmLocU_UnN_hR_add_right__992c985833d9
