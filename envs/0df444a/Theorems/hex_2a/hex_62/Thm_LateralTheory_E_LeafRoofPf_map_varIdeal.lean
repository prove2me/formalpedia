-- Prove2me | Theorems.hex_2a.hex_62.Thm_LateralTheory_E_LeafRoofPf_map_varIdeal
-- name    : LateralTheory.E.LeafRoofPf.map_varIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:43.028843+00:00
-- url     : https://prove2.me/theorems/2a627e02-4409-5f86-878c-b9ebde206b13
-- title:
--   Leaf Roof Pf: map var Ideal
-- statement:
--   The Leaf Roof Pf construction uses the map var Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofPf.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofPf.lean#L51-L54

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
import Theorems.hex_2b.hex_42.Thm_LateralTheory_E_t_E6Cut_map_varIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofPf

theorem LateralTheory.E.LeafRoofPf.map_varIdeal {d : ℕ} {C B W : Type} [CommRing C] [CommRing B] [CommRing W]
    (φ : MvPolynomial (Fin d) C →+* B) (α : B →+* W) :
    (varIdeal φ).map α = Ideal.span (Set.range fun j => α (φ (MvPolynomial.X j))) := by sorry
