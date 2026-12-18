-- Prove2me | solution 1 for GlobalTheory.T.character_group_finrank_le_min_signature_unitary_trait
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:54:28.610165+00:00
-- url     : https://prove2.me/submissions/b00783f9-0b54-4862-a9d5-2273e283d1ac

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_14.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTraitStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2b.hex_18.Thm_GlobalTheory_CharRank_finrank_le_min
import Theorems.hex_59.hex_86.Thm_GlobalTheory_UPoinc_UTrait_finrank_le_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : UTrait Xo c), Module.finrank (𝓞 E) T.P.D.toPre.X ≤ min Dw.p Dw.q := by
  first | exact @GlobalTheory.UPoinc.UTrait.finrank_le_min | exact GlobalTheory.UPoinc.UTrait.finrank_le_min | (intros; apply GlobalTheory.UPoinc.UTrait.finrank_le_min <;> assumption)
end _root_.GlobalTheory.T
