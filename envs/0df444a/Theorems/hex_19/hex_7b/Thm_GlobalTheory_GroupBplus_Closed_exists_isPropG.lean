-- Prove2me | Theorems.hex_19.hex_7b.Thm_GlobalTheory_GroupBplus_Closed_exists_isPropG
-- name    : GlobalTheory.GroupBplus.Closed.exists_isPropG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:25:31.696577+00:00
-- url     : https://prove2.me/theorems/197b09ec-e19d-547f-b689-543ba51c16b1
-- title:
--   Closed: exists is Prop G
-- statement:
--   The Closed construction uses the exists is Prop G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAbelianTypePropagation.lean#L28-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAbelianTypePropagation.lean#L28-L55

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_43.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupTorsionTowerStatement
import Definitions.hex_38.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleHeightEqSignatureDegreeStatement
import Definitions.hex_a7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateMapEquivariantIntegersStatement
import Definitions.hex_ca.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TatePointSurjectiveOnFiniteLevelStatement
import Definitions.hex_ea.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationWeilPairingEqStatement
import Definitions.hex_5d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapsEqOfEqualPairingsStatement
import Definitions.hex_23.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingFormulaAllPointsStatement
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueOfPairingInjectiveStatement
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueAmongDualMapsStatement
import Definitions.hex_8d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperPolarizationFromPairingStatement
import Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaTrivialOfPUnitStatement
import Definitions.hex_87.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagation
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed

theorem GlobalTheory.GroupBplus.Closed.exists_isPropG : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (p : ℕ)
    [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (t : SAB H (Sp k)), IsOfType Dw t →
      ∃ GG act pol θ ε τ, IsPropG (p := p) Dw t GG act pol θ ε τ := by sorry
