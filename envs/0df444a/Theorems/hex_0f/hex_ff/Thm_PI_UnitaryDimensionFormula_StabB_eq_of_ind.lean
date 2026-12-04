-- Prove2me | Theorems.hex_0f.hex_ff.Thm_PI_UnitaryDimensionFormula_StabB_eq_of_ind
-- name    : PI.UnitaryDimensionFormula.StabB.eq_of_ind
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:08:33.596152+00:00
-- url     : https://prove2.me/theorems/0fffaf46-eb95-59cc-ba7c-bb4341733a22
-- title:
--   Stab B: eq of ind
-- statement:
--   The Stab B construction uses the eq of ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/StabBoundHolds.lean#L212-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/StabBoundHolds.lean#L212-L251

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.StabB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {T : D.host.E}
omit T

theorem PI.UnitaryDimensionFormula.StabB.eq_of_ind (u : D.what₂.Word) (g1 g2 : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (h1 : g1 ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (h2 : g2 ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hf1 : ∀ a, g1 (X.fY a) = X.fY a) (hf2 : ∀ a, g2 (X.fY a) = X.fY a)
    (hq : ∀ x ∈ perpS (VS D) (X.Fu u).X, g1 x - g2 x ∈ (X.Fu u).X) : g1 = g2 := by sorry
