-- Prove2me | Theorems.hex_2b.hex_42.Thm_LateralTheory_E_t_E6Cut_map_varIdeal
-- name    : LateralTheory.E.t_E6Cut.map_varIdeal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:45.496768+00:00
-- url     : https://prove2.me/theorems/2b426e50-67d2-5a54-8e55-51d29dc6c64f
-- title:
--   t E6 Cut: map var Ideal
-- statement:
--   The t E6 Cut construction uses the map var Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartRing.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartRing.lean#L92-L94

import Definitions.hex_7d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterESix
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E6Cut

theorem LateralTheory.E.t_E6Cut.map_varIdeal {d : ℕ} {C B W : Type} [CommRing C] [CommRing B] [CommRing W] (φ : MvPolynomial (Fin d) C →+* B)
    (α : B →+* W) : (varIdeal φ).map α = Ideal.span (Set.range fun j => α (φ (MvPolynomial.X j))) := by sorry
