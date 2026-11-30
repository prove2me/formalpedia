-- Prove2me | Theorems.hex_22.hex_08.Thm_P2M_PI_OmLocU_resIdx_holds__8c1ec18917f3
-- name    : P2M_PI_OmLocU_resIdx_holds__8c1ec18917f3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:25.010949+00:00
-- url     : https://prove2.me/theorems/22082856-e3bf-5f2d-b586-6b37f299317e
-- title:
--   P2 M PI Om Loc U res Idx holds  8c1ec18917f3: P2 M PI Om Loc U res Idx holds  8c1ec18917f3
-- statement:
--   The P2 M PI Om Loc U res Idx holds  8c1ec18917f3 construction uses the P2 M PI Om Loc U res Idx holds  8c1ec18917f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/LatBasOHolds.lean#L69-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/LatBasOHolds.lean#L69-L69

import Mathlib
import Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
import Definitions.hex_b1.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_BasIntSmulMem
import Definitions.hex_e5.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_LatBasOHolds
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_resIdx_holds__8c1ec18917f3 : ResIdx v := by sorry

alias «PI».«OmLocU».«resIdx_holds'» := P2M_PI_OmLocU_resIdx_holds__8c1ec18917f3
