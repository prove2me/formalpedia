-- Prove2me | Theorems.hex_42.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_arrow_comp_cokernel_eq_zero
-- name    : GlobalTheory.CompanionTheory.GE.arrow_comp_cokernel_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:50:16.674641+00:00
-- url     : https://prove2.me/theorems/42a793f8-a88a-5601-84b8-d1a9302473f8
-- title:
--   GE: arrow comp cokernel eq zero
-- statement:
--   The GE construction uses the arrow comp cokernel eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L72-L74

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

theorem GlobalTheory.CompanionTheory.GE.arrow_comp_cokernel_eq_zero {C : X.Modules} {D T : Subobject C} (h : D ≤ T) :
    D.arrow ≫ cokernel.π T.arrow = 0 := by sorry
