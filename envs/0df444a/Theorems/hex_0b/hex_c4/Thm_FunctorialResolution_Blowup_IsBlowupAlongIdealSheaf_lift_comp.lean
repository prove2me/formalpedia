-- Prove2me | Theorems.hex_0b.hex_c4.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_lift_comp
-- name    : FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf.lift_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:47:15.371487+00:00
-- url     : https://prove2.me/theorems/0bc495de-b558-570d-9da2-c4ddce4417a5
-- title:
--   Is Blowup Along Ideal Sheaf: lift comp
-- statement:
--   The Is Blowup Along Ideal Sheaf construction uses the lift comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/Foundations/Blowup/BlowupExistence.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/Foundations/Blowup/BlowupExistence.lean#L33-L37

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open FunctorialResolution FunctorialResolution.Blowup
noncomputable section

theorem FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf.lift_comp {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowupAlongIdealSheaf π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : IsLocallyGeneratedByNonZeroDivisor (I.comap g)) :
    h.lift g hg ≫ π = g := by sorry
