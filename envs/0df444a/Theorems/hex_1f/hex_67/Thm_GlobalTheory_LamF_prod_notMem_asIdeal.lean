-- Prove2me | Theorems.hex_1f.hex_67.Thm_GlobalTheory_LamF_prod_notMem_asIdeal
-- name    : GlobalTheory.LamF.prod_notMem_asIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:25:02.080391+00:00
-- url     : https://prove2.me/theorems/1f67cfe6-8586-58cc-84a0-e9ab47c7634a
-- title:
--   Lam F: prod not Mem as Ideal
-- statement:
--   The Lam F construction uses the prod not Mem as Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsDetIdealLocalGenFullLattice.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsDetIdealLocalGenFullLattice.lean#L27-L30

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
omit [NumberField K]

theorem GlobalTheory.LamF.prod_notMem_asIdeal {n : ℕ} (p : HeightOneSpectrum (𝓞 K)) (s : Fin n → 𝓞 K)
    (hs : ∀ i, s i ∉ p.asIdeal) : ∏ i, s i ∉ p.asIdeal := by sorry
