-- Prove2me | Theorems.hex_3f.hex_48.Thm_LateralTheory_E_OpenCov_ptaPf_adj_comp
-- name    : LateralTheory.E.OpenCov_ptaPf.adj_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:55.279686+00:00
-- url     : https://prove2.me/theorems/3f486ac4-1a1a-57bd-b5f2-dbf4df59c599
-- title:
--   Open Cov pta Pf: adj comp
-- statement:
--   The Open Cov pta Pf construction uses the adj comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L20-L24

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

theorem LateralTheory.E.OpenCov_ptaPf.adj_comp {P Q : PSh} {G : Shv R} (φ : P ⟶ Q) (a : (free R).obj Q ⟶ G) :
    adj R ((free R).map φ ≫ a) = (freeP R).map φ ≫ adj R a := by sorry
