-- Prove2me | Theorems.hex_23.hex_58.Thm_LateralTheory_EtaleTrace_Cov_isPullback_equalizer
-- name    : LateralTheory.EtaleTrace.Cov.isPullback_equalizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:45.020509+00:00
-- url     : https://prove2.me/theorems/2358fbd3-c6a1-5bd3-bfe5-9243f1c86d95
-- title:
--   Cov: is Pullback equalizer
-- statement:
--   The Cov construction uses the is Pullback equalizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FibreOfEtalePf.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FibreOfEtalePf.lean#L8-L23

import Definitions.hex_4e.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_FibrePf
import Definitions.hex_63.hex_40.Def_Development_EtaleCohomology_EtaleTrace_FibreOfEtalePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.isPullback_equalizer {k : Type} [Field k] {X P : Scheme.{0}} (p : X ⟶ S k) (r : P ⟶ S k) (π : X ⟶ P)
    (hπ : π ≫ r = p) (t : Pt r) :
    IsPullback (equalizer.ι π (p ≫ t.1)) (equalizer.ι π (p ≫ t.1) ≫ p) π t.1 := by sorry
