-- Prove2me | Theorems.hex_47.hex_e6.Thm_Formalism_MainNotions_ColumnSystems_Pf_monomial_sum_eq_prod_tensor
-- name    : Formalism.MainNotions.ColumnSystems.Pf.monomial_sum_eq_prod_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:26:45.62403+00:00
-- url     : https://prove2.me/theorems/47e642c3-ec07-5b50-b633-220fee3239b3
-- title:
--   Pf: monomial sum eq prod tensor
-- statement:
--   The Pf construction uses the monomial sum eq prod tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L89-L92

import Definitions.hex_61.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreSys
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [instance] PreSys.finC PreSys.finM

theorem Formalism.MainNotions.ColumnSystems.Pf.monomial_sum_eq_prod_tensor {X : Loc} {O : Type} [CommRing O] [IsDomain O] {ι : Type} (s : Finset ι) (a : ι → MonH X) :
    (monomial (∑ i ∈ s, a i) (1 : KK O) : RHH O X) = ∏ i ∈ s, (monomial (a i) (1 : KK O) : RHH O X) := by sorry
