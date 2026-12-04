-- Prove2me | Theorems.hex_14.hex_e3.Thm_GlobalTheory_Mem_R3_Rw_LiftForms_exists_embed
-- name    : GlobalTheory.Mem.R3.Rw.LiftForms.exists_embed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:27:00.576484+00:00
-- url     : https://prove2.me/theorems/14e328e6-98ce-5eda-a1cc-68202b025517
-- title:
--   Lift Forms: exists embed
-- statement:
--   The Lift Forms construction uses the exists embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftDefiniteFormsEqUnitaryFormsClassSumPairing.lean#L14-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftDefiniteFormsEqUnitaryFormsClassSumPairing.lean#L14-L70

import Mathlib
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumsEqPairingsTopChainLiftsStatement
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_b6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftDefiniteFormsEqUnitaryFormsClassSumPairing
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.LiftForms

theorem GlobalTheory.Mem.R3.Rw.LiftForms.exists_embed {K N W : Type} [Field K] [AddCommGroup N] [Module ℂ N] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {σ : K →+* ℂ} {n : ℕ} (j : (Fin n → K) →ₛₗ[σ] W) (li : LinearIndependent ℂ (fun k => j (Pi.single k 1)))
    (sp : Submodule.span ℂ (Set.range fun k => j (Pi.single k 1)) = ⊤) (a : (Fin n → K) → N)
    (hadd : ∀ x y, a (x + y) = a x + a y) (hsmul : ∀ (c : K) x, a (c • x) = σ c • a x)
    (C : Submodule ℂ N) (ip : N → N → ℂ) (hC : PeterssonHilbertSpace.IsHermPos C ip) (hsp : Submodule.span ℂ (Set.range a) = C)
    (hip : ∀ x x', ⟪j x, j x'⟫_ℂ = ip (a x) (a x')) :
    ∃ J : W →ₗ[ℂ] N, Function.Injective J ∧ LinearMap.range J = C ∧ (∀ x x', ⟪x, x'⟫_ℂ = ip (J x) (J x')) ∧
      ∀ x, J (j x) = a x := by sorry
