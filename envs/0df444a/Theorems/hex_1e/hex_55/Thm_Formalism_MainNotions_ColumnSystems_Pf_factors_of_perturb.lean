-- Prove2me | Theorems.hex_1e.hex_55.Thm_Formalism_MainNotions_ColumnSystems_Pf_factors_of_perturb
-- name    : Formalism.MainNotions.ColumnSystems.Pf.factors_of_perturb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:20.44286+00:00
-- url     : https://prove2.me/theorems/1e557ffd-28fb-5999-8219-bc60fbf4041d
-- title:
--   Pf: factors of perturb
-- statement:
--   The Pf construction uses the factors of perturb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L72-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L72-L143

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.ColumnSystems.Pf.factors_of_perturb {Kf V V' : Type} [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module O V]
    [AddCommGroup V'] [Module O V'] {p : ℕ} {w : O} (hw : Irreducible w) (h2 : w ^ 2 = (p : O))
    (be : V → V' → Kf) (A : Submodule O V) (A' : Submodule O V') (n c : ℕ) (D : ℝ) (hD : 4 * D < (c : ℝ))
    (x : Fin n → V) (y : Fin n → V') (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A') (δ : Fin n → O)
    (hδ : ∀ i, δ i ≠ 0 ∧ vLEO p (δ i) D) (ν : Fin n → Fin n → O)
    (hT : ∀ i j, be (x i) (y j) = algebraMap O Kf ((if i = j then δ i else 0) + w ^ c * ν i j)) :
    FactorsLE p be A A' n D := by sorry
