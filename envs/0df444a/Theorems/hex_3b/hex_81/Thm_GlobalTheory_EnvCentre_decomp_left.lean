-- Prove2me | Theorems.hex_3b.hex_81.Thm_GlobalTheory_EnvCentre_decomp_left
-- name    : GlobalTheory.EnvCentre.decomp_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:21.103127+00:00
-- url     : https://prove2.me/theorems/3b8165fb-e3f8-53e4-aee2-f147bf39ac58
-- title:
--   Env Centre: decomp left
-- statement:
--   The Env Centre construction uses the decomp left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L117-L119

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterTensorProductMemRange
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
open GlobalTheory GlobalTheory.EnvCentre
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {M L₁ L₂ : Type} [LieRing M] [LieAlgebra ℂ M] [LieRing L₁] [LieAlgebra ℂ L₁]
  [LieRing L₂] [LieAlgebra ℂ L₂]

theorem GlobalTheory.EnvCentre.decomp_left (j₁ : L₁ →ₗ⁅ℂ⁆ M) (j₂ : L₂ →ₗ⁅ℂ⁆ M) (p₁ p₂ hc h11 h21 h12 h22 hs) (a) :
    decomp j₁ j₂ p₁ p₂ hc h11 h21 h12 h22 hs (a ⊗ₜ 1) = lift ℂ ((ι ℂ).comp j₁) a := by sorry
