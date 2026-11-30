-- Prove2me | Theorems.hex_00.hex_db.Thm_PI_OrbBoundF
-- name    : PI.OrbBoundF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:20:29.724948+00:00
-- url     : https://prove2.me/theorems/00db4cb0-ca05-5a1d-871b-69f97f2ec4b2
-- title:
--   PI: Orb Bound F
-- statement:
--   The PI construction uses the Orb Bound F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/OrbBoundF.lean#L3-L4
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/OrbBoundF.lean#L3-L4

import Definitions.hex_49.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_PrvFOfOrbitLetterBounds
import Definitions.hex_17.hex_ab.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbBoundF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PI.OrbBoundF : ∀ (D : Formalism.BasicNotions.D7) (L : Formalism.BasicNotions.SizeData₂ D) (X : Formalism.MainNotions.G.Inst D L) (K : Formalism.MainNotions.G.Consts) (ce : Formalism.BasicNotions.ErrC) (E : Formalism.MainNotions.OrbitPlaces.Ent D) (C6 C : ℝ), Formalism.MainNotions.OrbitPlaces.OrbitLetterBoundsAll C6 C → Formalism.MainNotions.OrbitPlaces.Shape D L X E → Formalism.MainNotions.OrbitPlaces.CLarge C6 C K ce → Formalism.MainNotions.OrbitPlaces.OrbitValuationBound E X K ce := by sorry
