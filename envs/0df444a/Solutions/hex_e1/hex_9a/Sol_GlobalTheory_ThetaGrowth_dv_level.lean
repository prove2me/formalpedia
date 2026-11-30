-- Prove2me | solution 1 for GlobalTheory.ThetaGrowth.dv_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:15:08.367191+00:00
-- url     : https://prove2.me/submissions/1a696a8b-d8b2-4557-a996-ab3c6455b192

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_OrientedHeis_heisO_comm_fin_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology Pointwise ENNReal
open GlobalTheory GlobalTheory.ThetaGrowth
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.ThetaGrowth
theorem _root_.solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) (z : RW T S) {f : WO S T → ℂ} {u : WO S T}
    (h0 : u.map (infPart D) = 0) (hu : heisO ψ S T u f = f) :
    heisO ψ S T u (dv θ σ S T z f) = dv θ σ S T z f := by
  obtain ⟨L, hL, -, e⟩ := exists_line h hψ z
  rw [e]
  funext w
  have : (fun t => heisO ψ S T (L t) f w) = fun t => heisO ψ S T u (heisO ψ S T (L t) f) w := by
    funext t; rw [heisO_comm_fin_real h0 (hL.2 t) hu]
  conv_rhs => unfold dLine; rw [this]
  unfold dLine
  rw [heisO, ← deriv_const_mul_field]
  rfl
end GlobalTheory.ThetaGrowth
