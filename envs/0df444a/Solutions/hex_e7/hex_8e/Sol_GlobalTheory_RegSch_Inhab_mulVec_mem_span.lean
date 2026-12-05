-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.mulVec_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:11:42.11675+00:00
-- url     : https://prove2.me/submissions/ebfc8eb2-69bb-46d1-9a3b-c6e5f49dbf2e

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}
theorem solution {k n : ℕ} (A : Matrix (Fin n) (Fin k) D.host.E) {N : Submodule (𝓞 D.host.E) (Fin k → D.host.E)}
    (hN : Submodule.IsLattice D.host.E N) {L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (h : ∀ a ∈ N, A *ᵥ a ∈ L)
    (z : Fin k → D.host.E) : A *ᵥ z ∈ Submodule.span D.host.E (L : Set (Fin n → D.host.E)) := by
  have h1 : Submodule.span D.host.E (N : Set (Fin k → D.host.E)) ≤
      (Submodule.span D.host.E (L : Set (Fin n → D.host.E))).comap A.mulVecLin :=
    Submodule.span_le.2 fun a ha => Submodule.subset_span (h a ha)
  exact h1 (by rw [hN.span_eq_top]; trivial)
