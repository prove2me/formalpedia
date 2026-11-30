-- Prove2me | Theorems.hex_30.hex_8a.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__comp_d_7a3e2042f476
-- name    : P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__comp_d_7a3e2042f476
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:50.484809+00:00
-- url     : https://prove2.me/theorems/308a13ea-9a1e-55c5-aee7-a34f72408fa5
-- title:
--   P2 M Lateral Theory Cohomological Purity Bd Img Pf T  comp d 7a3e2042f476: P2 M Lateral Theory Cohomological Purity Bd Img Pf T  comp d 7a3e2042f476
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Bd Img Pf T  comp d 7a3e2042f476 construction uses the P2 M Lateral Theory Cohomological Purity Bd Img Pf T  comp d 7a3e2042f476 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L36-L43

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e2.hex_ca.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
open LateralTheory.CohomologicalPurity.Bd.ImgPf
variable {S R : Type} [CommRing S] [CommRing R] {I : Cx S} {J : Cx R}
  (T0 : ∀ (P : PSh) (s : ℤ), ((free S).obj P ⟶ I.X s) →+ ((free R).obj P ⟶ J.X s))

theorem P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__comp_d_7a3e2042f476 (E : Spc) (p s t : ℤ) (φ : ((chains S).obj E).X p ⟶ I.X s)
    (hd : ∀ (P : PSh) (s t : ℤ) (φ : (free S).obj P ⟶ I.X s), T0 P t (φ ≫ I.d s t) = T0 P s φ ≫ J.d s t) :
    T' T0 E p t (φ ≫ I.d s t) = T' T0 E p s φ ≫ J.d s t := by sorry

alias «LateralTheory».«CohomologicalPurity».«Bd».«ImgPf».«T'_comp_d» := P2M_LateralTheory_CohomologicalPurity_Bd_ImgPf_T__comp_d_7a3e2042f476
