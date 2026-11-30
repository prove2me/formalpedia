-- Prove2me | Theorems.hex_04.hex_7f.Thm_LateralTheory_E_OpenCov_ptaPf_ext_of_cover
-- name    : LateralTheory.E.OpenCov_ptaPf.ext_of_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:05.071458+00:00
-- url     : https://prove2.me/theorems/047f2b37-0e0d-58f7-a885-6b59d77a7428
-- title:
--   Open Cov pta Pf: ext of cover
-- statement:
--   The Open Cov pta Pf construction uses the ext of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L44-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L44-L77

import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
import Definitions.hex_53.hex_37.Def_Development_EtaleCohomology_EtaleSheaves_OpenCovPtaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.OpenCov_ptaPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.OpenCov_ptaPf.ext_of_cover {U V X : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
    (hcov : Set.range f ∪ Set.range g = Set.univ) {G : Shv R} (a b : (free R).obj (yoneda.obj X) ⟶ G)
    (hf : (free R).map (yoneda.map f) ≫ a = (free R).map (yoneda.map f) ≫ b)
    (hg : (free R).map (yoneda.map g) ≫ a = (free R).map (yoneda.map g) ≫ b) : a = b := by sorry
