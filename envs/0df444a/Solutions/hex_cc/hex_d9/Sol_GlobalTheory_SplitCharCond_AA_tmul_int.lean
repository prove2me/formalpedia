-- Prove2me | solution 1 for GlobalTheory.SplitCharCond.AA_tmul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:08:25.498838+00:00
-- url     : https://prove2.me/submissions/f55f5681-cf46-4d41-a5a0-d4b4d467e173

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCharCond
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)
namespace GlobalTheory.SplitCharCond
theorem _root_.solution (hU : p.UnitAA) {η : Af D.host.F} (hη : η ∈ intAf D.host.F)
    (h0 : ∀ v, ¬ v = p.v → evalV D.host.F v η = 0) {a : D.host.E} (ha : a ∈ D.host.AA) :
    η ⊗ₜ[D.host.F] a ∈ intAE D := by
  let S : HSp D := Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral 1
  let L : Lat S := Submodule.span (𝓞 D.host.E) {fun _ => 1}
  let i : Fin S.rank := (0 : Fin 1)
  have h1 : (fun i => (pairA D.host.F 0 η) ⊗ₜ[D.host.F] (a * (fun _ : Fin S.rank => (1 : D.host.E)) i)) ∈
      latA S L (· = p.v) :=
    AddSubgroup.subset_closure ⟨η, hη, h0, a, ha, _, Submodule.mem_span_singleton_self _, rfl⟩
  rw [hU.2 S L] at h1
  have h2 : ∀ y ∈ latV S L (· = p.v), finPart D (y i) ∈ intAE D := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨α, hα, -, b, hb, x, hx, rfl⟩ := hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain rfl : b = 1 := hb
      refine AddSubgroup.subset_closure ⟨α, hα, r, ?_⟩
      change α ⊗ₜ[D.host.F] ((1 : D.host.E) * (r • (1 : D.host.E))) = _
      rw [one_mul, Algebra.smul_def, mul_one]
    | zero => rw [Pi.zero_apply, RingHom.map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Pi.add_apply, RingHom.map_add]; exact add_mem hx hy
    | neg x _ hx => rw [Pi.neg_apply, RingHom.map_neg]; exact neg_mem hx
  have h3 := h2 _ h1
  change η ⊗ₜ[D.host.F] (a * 1) ∈ intAE D at h3
  rwa [mul_one] at h3
end GlobalTheory.SplitCharCond
