-- Prove2me | Theorems.hex_32.hex_0f.Thm_GlobalTheory_SmoothForms_HeightCoset_infHt_le_normInf
-- name    : GlobalTheory.SmoothForms.HeightCoset.infHt_le_normInf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:45:41.629326+00:00
-- url     : https://prove2.me/theorems/320f9af2-e76c-5ee3-ab94-1c41cfb5c2d0
-- title:
--   Height Coset: inf Ht le norm Inf
-- statement:
--   The Height Coset construction uses the inf Ht le norm Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryAdelicHeightCosetLeNormInfPow.lean#L88-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryAdelicHeightCosetLeNormInfPow.lean#L88-L108

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.HeightCoset
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem GlobalTheory.SmoothForms.HeightCoset.infHt_le_normInf (hV : 0 < V.rank) (τ : D.what₂.Tau) (g : GA D V) :
    (infHt θ V τ g : ℝ) ≤ normInf θ V g := by sorry
