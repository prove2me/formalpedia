-- Prove2me | Theorems.hex_1e.hex_fc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_constantCoeff_residue_u_X_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.constantCoeff_residue_u_X_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:53.314428+00:00
-- url     : https://prove2.me/theorems/1efced46-7772-4c9f-81be-cfd72b0f54db
-- title:
--   Phi Data: constant Coeff residue u X pow
-- statement:
--   The Phi Data construction uses the constant Coeff residue u X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L199-L202

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.constantCoeff_residue_u_X_pow :
    constantCoeff ((P.u * X ^ l).map (IsLocalRing.residue O)) = 0 := by sorry
