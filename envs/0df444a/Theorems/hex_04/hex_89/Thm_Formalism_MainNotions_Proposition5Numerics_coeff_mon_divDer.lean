-- Prove2me | Theorems.hex_04.hex_89.Thm_Formalism_MainNotions_Proposition5Numerics_coeff_mon_divDer
-- name    : Formalism.MainNotions.Proposition5Numerics.coeff_mon_divDer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:35:16.702727+00:00
-- url     : https://prove2.me/theorems/04894cef-87eb-59ed-9994-0443335c45fa
-- title:
--   Proposition5 Numerics: coeff mon div Der
-- statement:
--   The Proposition5 Numerics construction uses the coeff mon div Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FactorLeProductSeven.lean#L26-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FactorLeProductSeven.lean#L26-L58

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_be.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FactorLeProductSeven
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {σ Kf : Type} [Field Kf]

theorem Formalism.MainNotions.Proposition5Numerics.coeff_mon_divDer (m a : σ →₀ ℕ) (F : MvPolynomial σ Kf) :
    (monomial m (1 : Kf) * divDer m F).coeff a = (∏ v ∈ m.support, (((a v).choose (m v) : ℕ) : Kf)) * F.coeff a := by sorry
