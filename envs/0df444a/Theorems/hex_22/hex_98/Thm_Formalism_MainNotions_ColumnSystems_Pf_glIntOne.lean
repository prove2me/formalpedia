-- Prove2me | Theorems.hex_22.hex_98.Thm_Formalism_MainNotions_ColumnSystems_Pf_glIntOne
-- name    : Formalism.MainNotions.ColumnSystems.Pf.glIntOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:05:45.23167+00:00
-- url     : https://prove2.me/theorems/2298fbb2-8be0-50aa-928f-97e6a03309ff
-- title:
--   Pf: gl Int One
-- statement:
--   The Pf construction uses the gl Int One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L66-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L66-L66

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

theorem Formalism.MainNotions.ColumnSystems.Pf.glIntOne {O : Type} [CommRing O] [IsDomain O] {σ : Type} : (1 : MvPolynomial σ (KK O)) ∈ IntPol O σ := by sorry
