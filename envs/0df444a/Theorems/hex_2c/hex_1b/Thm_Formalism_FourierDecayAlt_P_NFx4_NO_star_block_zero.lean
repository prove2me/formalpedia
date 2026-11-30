-- Prove2me | Theorems.hex_2c.hex_1b.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_star_block_zero
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.star_block_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:00:19.967373+00:00
-- url     : https://prove2.me/theorems/2c1b7f91-3243-4fc3-a997-8b664fba83d6
-- title:
--   NO: star block zero
-- statement:
--   The NO construction uses the star block zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1210-L1212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1210-L1212

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}

theorem Formalism.FourierDecayAlt.P.NFx4.NO.star_block_zero (hRel : d.Rel) {l : ℕ} {ρ ρ' : M.Ty P} (h : ¬ M.Up P l ρ ρ') :
    Pj d ρ * star (d.SS l) * Pj d ρ' = 0 := by sorry
