-- Prove2me | Theorems.hex_11.hex_cd.Thm_Formalism_L2_SG_Saturated_sat_BBF
-- name    : Formalism.L2.SG.Saturated.sat_BBF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:43:55.905126+00:00
-- url     : https://prove2.me/theorems/11cdd6ef-1371-5afa-b7e5-572e371de66c
-- title:
--   Saturated: sat BBF
-- statement:
--   The Saturated construction uses the sat BBF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L396-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L396-L409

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

theorem Formalism.L2.SG.Saturated.sat_BBF (p : HeightOneSpectrum (𝓞 D.host.F)) {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    (hI : BBIso (VS D) D.R.rS (gS D))
    (hF : ∀ P, QFun Λ (lf D F0) (PD D Λ (lf D F0) u') (fun F' => BBneP Λ (gS D) (lf D F0) F' P)) :
    IsSat Λ (lf D F0) (PD D Λ (lf D F0) u') (famOf _ _ _ (fun F' => BBneF D Λ (lf D F0) F' p)) ∧
      IsSat Λ (lf D F0) (PD D Λ (lf D F0) u') (famOf _ _ _ (fun F' => BBneF D Λ (lf D F0) F' p))ᶜ := by sorry
