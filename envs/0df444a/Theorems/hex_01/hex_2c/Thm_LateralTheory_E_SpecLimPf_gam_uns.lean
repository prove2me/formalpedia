-- Prove2me | Theorems.hex_01.hex_2c.Thm_LateralTheory_E_SpecLimPf_gam_uns
-- name    : LateralTheory.E.SpecLimPf.gam_uns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:01.831412+00:00
-- url     : https://prove2.me/theorems/012c8a67-5837-5c86-b3f6-930520977b39
-- title:
--   Spec Lim Pf: gam uns
-- statement:
--   The Spec Lim Pf construction uses the gam uns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecLimPf.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecLimPf.lean#L15-L19

import Definitions.hex_0d.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SpecLimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.SpecLimPf
open LateralTheory.E.LevelsGenPf

theorem LateralTheory.E.SpecLimPf.gam_uns {T : Scheme.{0}} {R : Type} [CommRing R] (h : R →+* Γ(T, ⊤)) : gam (uns h) = h := by sorry
