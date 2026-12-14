-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SiegelRep.cont_coef
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:42:09.301152+00:00
-- url     : https://prove2.me/submissions/71ebb441-3fb2-4d3c-addf-dad66049fa56

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_b7.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelRep
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
  {V : Submodule ℂ (G → ℂ)} [FiniteDimensional ℂ V]
theorem solution (hV : ∀ v ∈ V, ∀ k : K, (fun x => v (x * (k : G))) ∈ V)
    (hc : ∀ v ∈ V, Continuous v) (ℓ : Module.Dual ℂ V) (v : V) :
    Continuous fun k : K => ℓ (rt hV k⁻¹ v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
