-- Prove2me | Theorems.hex_12.hex_6f.Thm_GlobalTheory_LamF_valuation_smul_le
-- name    : GlobalTheory.LamF.valuation_smul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:22:29.697515+00:00
-- url     : https://prove2.me/theorems/126f5cec-bdd3-5217-9de9-e74058f1cd2c
-- title:
--   Lam F: valuation smul le
-- statement:
--   The Lam F construction uses the valuation smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsDetIdealLocalGenFullLattice.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsDetIdealLocalGenFullLattice.lean#L39-L42

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_d2.hex_3d.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ProdMulLeDetIdeal
import Definitions.hex_46.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDetIdealLocalGenFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.LamCM WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LamF
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LamF.valuation_smul_le (p : HeightOneSpectrum (𝓞 K)) (s : 𝓞 K) (c : K) :
    p.valuation K (s • c) ≤ p.valuation K c := by sorry
