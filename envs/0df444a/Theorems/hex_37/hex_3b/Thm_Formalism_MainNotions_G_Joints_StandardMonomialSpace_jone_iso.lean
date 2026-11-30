-- Prove2me | Theorems.hex_37.hex_3b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_iso
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:37.760133+00:00
-- url     : https://prove2.me/theorems/373b95ab-9b82-5ea7-9d32-b47c9bd5a17f
-- title:
--   Standard Monomial Space: jone iso
-- statement:
--   The Standard Monomial Space construction uses the jone iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2174-L2180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2174-L2180

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_iso [CharZero Fd] (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
    (he : Function.Injective e) (lam : Fin m → ℤ) (x : MvPolynomial (Fin N × Fin k) Fd)
    (hx : x ∈ isoSub (glOpsE Fd LL S e) lam) : x.IsWeightedHomogeneous (jone_w LL S e) (∑ a, lam a) := by sorry
