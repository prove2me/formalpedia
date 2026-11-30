-- Prove2me | Theorems.hex_02.hex_51.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pol_deg_zero
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.pol_deg_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:47:42.661408+00:00
-- url     : https://prove2.me/theorems/02516be9-a8fe-4763-ab05-b8eb535740ef
-- title:
--   Standard Monomial Space: pol deg zero
-- statement:
--   The Standard Monomial Space construction uses the pol deg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L907-L916
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L907-L916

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.pol_deg_zero {R ι : Type} [CommRing R] {n : ℕ} {d : ι → ℕ} {g : MvPolynomial (ι × Fin n) R}
    (hg : g ∈ Pol R n d) (h0 : g ≠ 0) (i : ι) (hi : ∀ c, (i, c) ∉ g.vars) : d i = 0 := by sorry
