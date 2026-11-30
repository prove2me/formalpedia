-- Prove2me | Theorems.hex_18.hex_d7.Thm_GlobalTheory_MixModel_Check_adjoint_nB_incAdj
-- name    : GlobalTheory.MixModel.Check.adjoint_nB_incAdj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:42:59.669136+00:00
-- url     : https://prove2.me/theorems/18d79580-3da1-4544-b5db-87638b96994b
-- title:
--   Check: adjoint n B inc Adj
-- statement:
--   The Check construction uses the adjoint n B inc Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MixedModelTargetHeisenbergAnisotropicPart.lean#L140-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MixedModelTargetHeisenbergAnisotropicPart.lean#L140-L151

import Mathlib
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel GlobalTheory.MixModel.Check
open GlobalTheory.OrientedHeis HypDec
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (μ : Measure (Mx D ρ S.rank)) (𝓕 : Set (Mx D ρ S.rank))
variable {μ 𝓕}

theorem GlobalTheory.MixModel.Check.adjoint_nB_incAdj (b : Mx D ρ T₀.rank) (y : Mx D S.rank ρ) :
    incA D D.host.xi0 • (giA S ⬝ (adj (d.p0 ⬝ (mt T (d.nB b)⁻¹ ⬝ d.incAdj S y)) ⬝ gA T₀)) = y ⬝ b := by sorry
