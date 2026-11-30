-- Prove2me | Theorems.hex_0b.hex_c3.Thm_PI_VolSemiDirect_W_Md_phi_mul
-- name    : PI.VolSemiDirect.W.Md.phi_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:55:10.056056+00:00
-- url     : https://prove2.me/theorems/0bc3b0be-c4fc-561e-9cba-4c2e2a35d694
-- title:
--   Md: phi mul
-- statement:
--   The Md construction uses the phi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/HeisenbergCoordinatesMul.lean#L288-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/HeisenbergCoordinatesMul.lean#L288-L301

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_cc.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ReflectionFixesNormal
import Definitions.hex_65.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HeisenbergCoordinatesMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
variable (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (h2 : (2 : E) ≠ 0)
include hσσ hJ hP h2

theorem PI.VolSemiDirect.W.Md.phi_mul (n₀ n : FrameUnipotentSubgroup R σ J P) :
    wv (phiW hσσ hJ hP (n₀ * n)) = wv (phiW hσσ hJ hP n₀) + wv (phiW hσσ hJ hP n) ∧
      phiSv hσσ hJ hP (n₀ * n) = phiSv hσσ hJ hP n₀ + phiSv hσσ hJ hP n +
        betaM R σ J (wv (phiW hσσ hJ hP n₀)) (wv (phiW hσσ hJ hP n)) := by sorry
