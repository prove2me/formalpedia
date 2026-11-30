-- Prove2me | Theorems.hex_19.hex_df.Thm_GlobalTheory_ParahoricSph_exists_rid_ne_zero
-- name    : GlobalTheory.ParahoricSph.exists_rid_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:42:02.109335+00:00
-- url     : https://prove2.me/theorems/19df144e-26cd-553a-a1fb-d9c1cec46c1f
-- title:
--   Parahoric Sph: exists rid ne zero
-- statement:
--   The Parahoric Sph construction uses the exists rid ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalFactorsOfParahoricVectorTwoBlockProduct.lean#L36-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalFactorsOfParahoricVectorTwoBlockProduct.lean#L36-L51

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalFactorsOfParahoricVectorTwoBlockProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricSph
open Matrix
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.ParahoricSph.exists_rid_ne_zero {x : V ⊗[ℂ] W} (hx : x ≠ 0) :
    ∃ φ : W →ₗ[ℂ] ℂ, TensorProduct.rid ℂ V (φ.lTensor V x) ≠ 0 := by sorry
