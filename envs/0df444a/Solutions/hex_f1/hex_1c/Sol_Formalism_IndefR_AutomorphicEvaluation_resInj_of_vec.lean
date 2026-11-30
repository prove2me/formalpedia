-- Prove2me | solution 1 for Formalism.IndefR.AutomorphicEvaluation.resInj_of_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:26.413273+00:00
-- url     : https://prove2.me/submissions/dfd5c4c9-ee18-4b76-9867-62ca36d87b02

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.AutomorphicEvaluation
theorem _root_.solution (M : DSModel V S) (C : Submodule ℂ (MMap M)) {TK : Type} [AddCommGroup TK] [Module ℂ TK]
    (emb : TK →ₗ[ℂ] ⨂[ℂ] τ, M.sm τ) (h : ResInjVec M C)
    (hv : ∃ v : M.Vec, (∀ τ, (v τ : M.H τ) ≠ 0) ∧ ∃ x, emb x = PiTensorProduct.tprod ℂ v) : ResInj M C emb := by
  intro T hT h0
  obtain ⟨v, hv0, x, hx⟩ := hv
  refine h T hT v hv0 ?_
  have h1 := LinearMap.congr_fun h0 x
  rw [LinearMap.comp_apply, hx, PiTensorProduct.lift.tprod, LinearMap.zero_apply] at h1
  exact h1
end Formalism.IndefR.AutomorphicEvaluation
