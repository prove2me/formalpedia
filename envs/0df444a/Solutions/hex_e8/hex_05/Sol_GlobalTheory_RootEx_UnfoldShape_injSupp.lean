-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.injSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:44.051133+00:00
-- url     : https://prove2.me/submissions/dc259283-8b13-4480-861d-437f77371a02

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeStdLatAndAct
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRepsOfFg
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabiliserFiniteCosetsMod
import Definitions.hex_4d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotent
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralPeriodicEqMeasureMulSumCosets
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolFreePerLatStdLat
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexPerLat
import Definitions.hex_f3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecAuxiliaryBasisVectorSumFinApply
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_RootEx_UnfoldShape_coe_ne_zero
import Theorems.hex_39.hex_b6.Thm_GlobalTheory_RootEx_UnfoldShape_smul_inX
import Theorems.hex_a2.hex_6b.Thm_GlobalTheory_RootEx_UnfoldShape_suppIn_opE
import Theorems.hex_e5.hex_da.Thm_GlobalTheory_RootEx_UnfoldShape_exists_pt_ne_zero
import Theorems.hex_47.hex_dd.Thm_GlobalTheory_RootEx_UnfoldShape_inX_mem_chainLat
import Theorems.hex_3b.hex_52.Thm_GlobalTheory_RootEx_UnfoldShape_mem_smul_iff_inv
import Theorems.hex_47.hex_a0.Thm_GlobalTheory_RootEx_UnfoldShape_pt_mulVec_inX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
set_option linter.unusedSectionVars false
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.RootEx.UnfoldShape
theorem _root_.solution {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) (ψ : AddChar k Circle) (ν : Measure k)
    (L' : Submodule 𝒪[k] (n' → k)) : InjSupp ϖ ψ ν n c L' := by
  intro L _ Ψ _ hS _ hI x₀ hx
  have h0 := coe_ne_zero hϖ
  refine ⟨suppIn_opE ψ ν hS x₀ hx, fun v hv hxv => ?_⟩
  obtain ⟨y, -, hy⟩ := exists_pt_ne_zero hx
  have := (hI _ hy).2 _ (inX_mem_chainLat.2 hv) (by
    rw [pt_mulVec_inX, mem_smul_iff_inv h0, smul_inX, inX_mem_chainLat]
    exact (mem_smul_iff_inv h0).1 hxv)
  rw [mem_smul_iff_inv h0, smul_inX, inX_mem_chainLat] at this
  exact (mem_smul_iff_inv h0).2 this
end GlobalTheory.RootEx.UnfoldShape
