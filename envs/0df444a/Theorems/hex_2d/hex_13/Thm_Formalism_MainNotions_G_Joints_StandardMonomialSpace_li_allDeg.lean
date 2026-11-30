-- Prove2me | Theorems.hex_2d.hex_13.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_li_allDeg
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_allDeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:43:01.247128+00:00
-- url     : https://prove2.me/theorems/2d132133-e379-5487-add9-b09c5700b9c8
-- title:
--   Standard Monomial Space: li all Deg
-- statement:
--   The Standard Monomial Space construction uses the li all Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1300-L1342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1300-L1342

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_allDeg (O : Type) [CommRing O] (N n : ℕ) (LL : Letters (Fin N))
    (h : ∀ B : Fin N → ℕ,
      LinearIndependent O (fun x : {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} =>
        Psi O x.1.1.mu x.1.2) ∧
      Submodule.span O {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi O P.mu I} =
        Pol O n B) :
    LinearIndependent O (fun x : li_Idx n N LL => Psi O x.1.1 x.1.2) := by sorry
