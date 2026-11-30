-- Prove2me | Theorems.hex_27.hex_d0.Thm_Formalism_MainNotions_BesselShellMomentBounds_bessel_admissible_iff_open
-- name    : Formalism.MainNotions.BesselShellMomentBounds.bessel_admissible_iff_open
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:47:02.193499+00:00
-- url     : https://prove2.me/theorems/27d08ecb-5a76-531e-b07e-fc2399fa95ee
-- title:
--   Bessel Shell Moment Bounds: bessel admissible iff open
-- statement:
--   The Bessel Shell Moment Bounds construction uses the bessel admissible iff open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1032-L1040
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1032-L1040

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates

theorem Formalism.MainNotions.BesselShellMomentBounds.bessel_admissible_iff_open (hL : Formalism.MainNotions.S.UnitaryLevelOperators.stLetters) (hW : Formalism.MainNotions.S.UnitaryLevelOperators.stWaveLetters) (D : D7) (Gm : GM)
    (CB Co Cd C0 CA Cg₁ Cg₂ c C₁ : ℝ) (Ks : ℕ) (E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq : ℝ) :
    admitted D Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq ↔
      AdmOpen D Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq := by sorry
