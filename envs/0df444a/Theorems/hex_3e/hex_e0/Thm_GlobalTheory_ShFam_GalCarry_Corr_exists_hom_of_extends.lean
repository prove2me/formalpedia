-- Prove2me | Theorems.hex_3e.hex_e0.Thm_GlobalTheory_ShFam_GalCarry_Corr_exists_hom_of_extends
-- name    : GlobalTheory.ShFam.GalCarry.Corr.exists_hom_of_extends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:48:48.833488+00:00
-- url     : https://prove2.me/theorems/3ee014b0-0aff-5735-83e1-a9dd2d525b49
-- title:
--   Corr: exists hom of extends
-- statement:
--   The Corr construction uses the exists hom of extends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendGenericPointMorphismOfStalks.lean#L10-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendGenericPointMorphismOfStalks.lean#L10-L78

import Mathlib
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_98.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendGenericPointMorphismOfStalks
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
open Limits

theorem GlobalTheory.ShFam.GalCarry.Corr.exists_hom_of_extends (F : Type) [Field F] (Y Y' : Var F) (p' : Sp Y.Fn ⟶ Y'.X)
    (hp : p' ≫ Y'.str = genericPt Y ≫ Y.str)
    (hl : ∀ y : Y.X, ∃ l : Sp (Y.X.presheaf.stalk y) ⟶ Y'.X,
      spMap (algebraMap (Y.X.presheaf.stalk y) Y.Fn) ≫ l = p') :
    ∃ φ : Y.X ⟶ Y'.X, genericPt Y ≫ φ = p' ∧ φ ≫ Y'.str = Y.str := by sorry
