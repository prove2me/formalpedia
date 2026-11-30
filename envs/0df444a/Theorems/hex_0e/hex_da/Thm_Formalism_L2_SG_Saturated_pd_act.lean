-- Prove2me | Theorems.hex_0e.hex_da.Thm_Formalism_L2_SG_Saturated_pd_act
-- name    : Formalism.L2.SG.Saturated.pd_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:17.536443+00:00
-- url     : https://prove2.me/theorems/0edaf777-1c36-5b92-a040-0f671264ec48
-- title:
--   Saturated: pd act
-- statement:
--   The Saturated construction uses the pd act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L378-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L378-L383

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.Saturated.pd_act (hPD : PDIso D) {Λ : Submodule (𝓞 D.host.E) (VS D).V} (β : AutF Λ (lf D F0))
    {F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} (h : PD D Λ (lf D F0) u' F') :
    PD D Λ (lf D F0) u' (act β F') := by sorry
