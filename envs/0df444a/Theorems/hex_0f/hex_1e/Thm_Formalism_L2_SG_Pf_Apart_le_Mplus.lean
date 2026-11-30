-- Prove2me | Theorems.hex_0f.hex_1e.Thm_Formalism_L2_SG_Pf_Apart_le_Mplus
-- name    : Formalism.L2.SG.Pf.Apart_le_Mplus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:52.137132+00:00
-- url     : https://prove2.me/theorems/0f1e4391-0dc0-55c8-aa39-97f7b07526a1
-- title:
--   Pf: Apart le Mplus
-- statement:
--   The Pf construction uses the Apart le Mplus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1306-L1309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1306-L1309

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {F' : LFlag S r T'}

theorem Formalism.L2.SG.Pf.Apart_le_Mplus (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) : Apart Λ F ≤ Mplus Λ g F F' ξ := by sorry
