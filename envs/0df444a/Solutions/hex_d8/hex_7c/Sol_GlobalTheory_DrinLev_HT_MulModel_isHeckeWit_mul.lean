-- Prove2me | solution 1 for GlobalTheory.DrinLev.HT.MulModel.isHeckeWit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:36:31.686772+00:00
-- url     : https://prove2.me/submissions/81d6e2f3-48b4-4054-a97e-0c652965027f

import Mathlib
import Definitions.hex_1c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsHeckeMapLevRefl
import Definitions.hex_81.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetIsHeckeOne
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
import Theorems.hex_81.hex_49.Thm_GlobalTheory_DrinLev_HT_MulModel_isIsogWit_mul
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.AV GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo
open GlobalTheory GlobalTheory.DrinLev GlobalTheory.DrinLev.HT GlobalTheory.DrinLev.HT.MulModel
open GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R}
variable {G : HTGroup p} (L : Link D G)
namespace GlobalTheory.DrinLev.HT.MulModel
theorem _root_.solution {N : ℕ} (M : Model b N) (c : ℕ) (hc : c.Coprime p) :
    IsHeckeWit L 1 M M (𝟙 M.X) M.univ (𝟙 _ ^ c) (𝟙 _ ^ c) c (c * c) (GlobalTheory.UPel.HT.EtLev.LevForget.idMap M.univ) :=
  ⟨Category.id_comp _, isIsogWit_mul L M.univ c hc⟩
end GlobalTheory.DrinLev.HT.MulModel
