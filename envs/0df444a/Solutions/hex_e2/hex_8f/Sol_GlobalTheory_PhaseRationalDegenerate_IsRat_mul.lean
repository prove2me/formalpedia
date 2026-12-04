-- Prove2me | solution 1 for GlobalTheory.PhaseRationalDegenerate.IsRat.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:55:46.22886+00:00
-- url     : https://prove2.me/submissions/3da50ca8-5d4f-4e9b-a1b9-ad8ca13419ca

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhaseRationalDegenerate
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj
  ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {C : Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}
  (O : OMDat C R i Tp tup) (κ : WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : (R.MW i (sg0 D A)).Vec)
  (cc : (C.U ((i : ℕ) + 1) O.s0).Comp → ℂ)
namespace GlobalTheory.PhaseRationalDegenerate
namespace IsRat
theorem _root_.solution (b : D.what₂.LL) {F : GA D (Wc D i) → ℂ} (h : IsRat O κ cc F) : IsRat O κ cc (D.what₂.embLL b • F) := by
  obtain ⟨n, a, f, hf⟩ := h
  refine ⟨n, fun k => b * a k, f, fun x => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hf x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]; ring
end IsRat
end GlobalTheory.PhaseRationalDegenerate
