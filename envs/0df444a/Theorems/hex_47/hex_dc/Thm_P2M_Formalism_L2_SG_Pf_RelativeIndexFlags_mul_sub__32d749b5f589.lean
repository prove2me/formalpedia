-- Prove2me | Theorems.hex_47.hex_dc.Thm_P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_mul_sub__32d749b5f589
-- name    : P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_mul_sub__32d749b5f589
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:38:51.604516+00:00
-- url     : https://prove2.me/theorems/47dc8331-b856-5dbc-908e-21d8664431f6
-- title:
--   P2 M Formalism L2 SG Pf Relative Index Flags mul sub  32d749b5f589: P2 M Formalism L2 SG Pf Relative Index Flags mul sub  32d749b5f589
-- statement:
--   The P2 M Formalism L2 SG Pf Relative Index Flags mul sub  32d749b5f589 construction uses the P2 M Formalism L2 SG Pf Relative Index Flags mul sub  32d749b5f589 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L79-L83

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}

theorem P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_mul_sub__32d749b5f589 {g h : S.V ≃ₗ[E] S.V} {A B : Submodule E S.V} (hAB : A ≤ B)
    (hg : ∀ x ∈ B, g x - x ∈ A) (hh : ∀ x ∈ B, h x - x ∈ A) : ∀ x ∈ B, g (h x) - x ∈ A := by sorry

alias «Formalism».«L2».«SG».«Pf».«RelativeIndexFlags».«mul_sub'» := P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_mul_sub__32d749b5f589
