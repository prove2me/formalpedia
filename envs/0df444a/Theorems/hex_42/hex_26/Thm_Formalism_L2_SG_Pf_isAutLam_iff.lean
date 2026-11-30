-- Prove2me | Theorems.hex_42.hex_26.Thm_Formalism_L2_SG_Pf_isAutLam_iff
-- name    : Formalism.L2.SG.Pf.isAutLam_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:04:59.734187+00:00
-- url     : https://prove2.me/theorems/4226e81f-52d7-43db-b4f4-8398b883adac
-- title:
--   Pf: is Aut Lam iff
-- statement:
--   The Pf construction uses the is Aut Lam iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L42-L46

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.isAutLam_iff (Λ : Submodule (𝓞 E) S.V) (g : S.V ≃ₗ[E] S.V) :
    IsAutLam S Λ g ↔ (∀ x y, S.hT (g x) (g y) = S.hT x y) ∧ ∀ x, g x ∈ Λ ↔ x ∈ Λ := by sorry
