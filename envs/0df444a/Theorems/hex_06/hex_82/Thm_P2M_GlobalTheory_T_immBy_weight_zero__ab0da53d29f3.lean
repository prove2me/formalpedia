-- Prove2me | Theorems.hex_06.hex_82.Thm_P2M_GlobalTheory_T_immBy_weight_zero__ab0da53d29f3
-- name    : P2M_GlobalTheory_T_immBy_weight_zero__ab0da53d29f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:38:56.251922+00:00
-- url     : https://prove2.me/theorems/0682f748-4d36-43ed-820b-34175fcf9193
-- title:
--   P2 M Global Theory T imm By weight zero  ab0da53d29f3: P2 M Global Theory T imm By weight zero  ab0da53d29f3
-- statement:
--   The P2 M Global Theory T imm By weight zero  ab0da53d29f3 construction uses the P2 M Global Theory T imm By weight zero  ab0da53d29f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ImmByWeightZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ImmByWeightZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZero
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_immBy_weight_zero__ab0da53d29f3 : Out.Laws → Out.Laws2 → (∀ (k : Type) [Field k] [IsAlgClosed k] (Φ : FibPre k) (g N N' : ℕ) (q : QuadraticMap ℤ Φ.E.X ℝ) (J : Type) [Fintype J] (cls : J → Φ.E.X) (F : J → (Φ.H 1).Sec) (π : Φ.Pol N), Big g N N' → Φ.Good N q cls F → π.PB.g + Module.finrank ℤ Φ.E.X = g → ImmBy Φ.G.hom (Φ.H 1) F {i | cls i = 0}) := by sorry

alias «GlobalTheory».«T».«immBy_weight_zero'» := P2M_GlobalTheory_T_immBy_weight_zero__ab0da53d29f3
