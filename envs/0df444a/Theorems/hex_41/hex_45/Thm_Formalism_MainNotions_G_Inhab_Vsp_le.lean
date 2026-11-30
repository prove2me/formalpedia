-- Prove2me | Theorems.hex_41.hex_45.Thm_Formalism_MainNotions_G_Inhab_Vsp_le
-- name    : Formalism.MainNotions.G.Inhab.Vsp_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:04.029225+00:00
-- url     : https://prove2.me/theorems/41457b7e-4132-5bb0-8206-ec9a1f44a518
-- title:
--   Inhab: Vsp le
-- statement:
--   The Inhab construction uses the Vsp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPa.lean#L82-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPa.lean#L82-L98

import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

theorem Formalism.MainNotions.G.Inhab.Vsp_le {n' m : ℕ} : Vsp K (fun _ _ => 0 : Fin n' → Fin (m + 1) → ℤ) ≤ Submodule.span K {1} := by sorry
