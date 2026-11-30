-- Prove2me | Theorems.hex_06.hex_b6.Thm_Formalism_L2_SG_Pf_bmap_sub_mem
-- name    : Formalism.L2.SG.Pf.bmap_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:57:19.119896+00:00
-- url     : https://prove2.me/theorems/06b63bc0-5bca-5e03-a57b-82a7a112e67e
-- title:
--   Pf: bmap sub mem
-- statement:
--   The Pf construction uses the bmap sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1104-L1116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1104-L1116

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e f : Fin r → S.V)
variable {e f}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hee

theorem Formalism.L2.SG.Pf.bmap_sub_mem (δ : S.V ≃ₗ[E] S.V) (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hX : ∀ x ∈ Submodule.span E (Set.range e), δ x ∈ Submodule.span E (Set.range e))
    (hX' : ∀ x ∈ Submodule.span E (Set.range e), δ.symm x ∈ Submodule.span E (Set.range e))
    (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
    (x : S.V) (hx : ∀ a, S.hT (e a) x = 0) :
    δ x - bmap e f δ x ∈ Submodule.span E (Set.range e) := by sorry
