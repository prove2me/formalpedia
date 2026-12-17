-- Prove2me | Theorems.hex_01.hex_40.Thm_GlobalTheory_UPel_HT_Unif_exists_unifAt
-- name    : GlobalTheory.UPel.HT.Unif.exists_unifAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:09:03.709997+00:00
-- url     : https://prove2.me/theorems/01400d58-31b3-56b0-8bfa-c009e8f18124
-- title:
--   Unif: exists unif At
-- statement:
--   The Unif construction uses the exists unif At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexUniformisationHarrisTaylor.lean#L156-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexUniformisationHarrisTaylor.lean#L156-L184

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_9c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexFibreExponentialFullLatticeStatement
import Definitions.hex_bc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLinearLiftOfAbelianEndomorphismStatement
import Definitions.hex_06.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveRiemannFormOfRelAmpleExponentialStatement
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointIffBiextensionPullbacksIsomorphicStatement
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionUniformisingSpaceIsTypeStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomConjOfTraceEqHarrisTaylorOrderStatement
import Definitions.hex_4c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClassStatement
import Definitions.hex_74.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtTransportIsometryStatement
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomMatrixLiftOfOrderActionExponentialStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImHermFormAlternatingNondegenerateOnLatticeStatement
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearEquivIntertwiningStatement
import Definitions.hex_6e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexUniformisationHarrisTaylor
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Unif

theorem GlobalTheory.UPel.HT.Unif.exists_unifAt : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (σ : R →+* ℂ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (o : Obj b N (spMap σ)) h hL, 0 < N → N.Coprime p → b.IsType σ ρ → ∃ D' t Q e, D.Cls N D' t ∧ UnifAt (o.fam h hL) σ ρ N D' t Q (𝟙 _) e := by sorry
