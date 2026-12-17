-- Prove2me | Theorems.hex_39.hex_b4.Thm_GlobalTheory_T_polarization_part_of_pulled_action
-- name    : GlobalTheory.T.polarization_part_of_pulled_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:28:55.770666+00:00
-- url     : https://prove2.me/theorems/39b41891-6261-5aca-8bf4-0638bfb8749d
-- title:
--   T: polarization part of pulled action
-- statement:
--   The T construction uses the polarization part of pulled action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationPartOfPulledActionStatement.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationPartOfPulledActionStatement.lean#L12-L16

import Mathlib
import Definitions.hex_f8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledAction
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledActionStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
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
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polarization_part_of_pulled_action : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ (B : ℝ) (q : ℕ) [Fact q.Prime], q ∉ FlagAr.setB O.Y B →
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharP Ω q] (x : Sp Ω ⟶ O.s.T.Z.X) (G : Over (Sp Ω)) [GrpObj G]
    (i : OAct (𝓞 D.host.E) G) (φ : G.left ⟶ O.s.T.Z.t.G.left), IsActPull i O.s.T.Z.t.act x φ →
    PolPart (O.A.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) i := by sorry
