-- Prove2me | Theorems.hex_48.hex_12.Thm_PositivityTheory_HtPt_Farsharp_supN_smul
-- name    : PositivityTheory.HtPt.Farsharp.supN_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:20.659798+00:00
-- url     : https://prove2.me/theorems/48128b63-4f2d-54d8-a359-809aaf52d71f
-- title:
--   Farsharp: sup N smul
-- statement:
--   The Farsharp construction uses the sup N smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpA.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpA.lean#L59-L65

import Mathlib
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_bd.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpA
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
open TensorProduct Coalgebra WithConv GlobalTheory.GroupLikeDerivation
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Farsharp
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {O : Type} [CommRing O] [Algebra O C] (hO : ∀ o : O, ‖algebraMap O C o‖ ≤ 1)
  {M : Type} [AddCommGroup M] [Module O M]
omit [IsUltrametricDist C]

theorem PositivityTheory.HtPt.Farsharp.supN_smul (c : C) (f : WithConv (M →ₗ[O] C)) :
    supN (c • f) = ‖c‖ * supN f := by sorry
