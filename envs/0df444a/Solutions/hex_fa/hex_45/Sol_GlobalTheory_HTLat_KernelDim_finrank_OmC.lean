-- Prove2me | solution 1 for GlobalTheory.HTLat.KernelDim.finrank_OmC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:59:40.865478+00:00
-- url     : https://prove2.me/submissions/7181f42d-cd4b-49b4-a544-7c472aa93f94

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFreeFiniteBijectiveOfSmooth
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWEqDimension
import Theorems.hex_80.hex_d5.Thm_GlobalTheory_HTLat_OmegaRank_finrank_omega_Gt
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_HTLat_Point_omega_free_finite_bijective
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_finrank_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.KernelDim
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C]
  [IsScalarTower ℤ_[p] O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
namespace GlobalTheory.HTLat.KernelDim
theorem _root_.solution : Module.finrank C P.OmC = P.A.g := by
  haveI := P.isLocalRing
  haveI := (Point.omega_free_finite_bijective p C v O Λ P).1
  rw [Module.finrank_baseChange, OmegaRank.finrank_omega_Gt p C v O Λ P]
end GlobalTheory.HTLat.KernelDim
