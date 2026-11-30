-- Prove2me | Theorems.hex_36.hex_02.Thm_GlobalTheory_UPel_HT_Hecke_ProdGalois_grpScheme_square_hom_ext_fst_snd
-- name    : GlobalTheory.UPel.HT.Hecke.ProdGalois.grpScheme_square_hom_ext_fst_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:40:14.883957+00:00
-- url     : https://prove2.me/theorems/3602b630-de3a-5c5d-b163-fccfa6353daa
-- title:
--   Prod Galois: grp Scheme square hom ext fst snd
-- statement:
--   The Prod Galois construction uses the grp Scheme square hom ext fst snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGaloisCoverGrpSchemeSquareProductMap.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGaloisCoverGrpSchemeSquareProductMap.lean#L26-L28

import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGaloisCoverGrpSchemeSquareProductMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.ProdGalois
variable {S : Scheme.{0}}

theorem GlobalTheory.UPel.HT.Hecke.ProdGalois.grpScheme_square_hom_ext_fst_snd {A : Over S} {X : Scheme.{0}} {a b : X ⟶ (G2 A).left}
    (h₁ : a ≫ (fst A A).left = b ≫ (fst A A).left) (h₂ : a ≫ (snd A A).left = b ≫ (snd A A).left) : a = b := by sorry
