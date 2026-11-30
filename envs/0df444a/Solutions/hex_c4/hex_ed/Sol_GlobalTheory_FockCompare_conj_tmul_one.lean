-- Prove2me | solution 1 for GlobalTheory.FockCompare.conj_tmul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:54:03.891223+00:00
-- url     : https://prove2.me/submissions/f8eae252-6e3e-4c44-bfa4-6f31e71a5ebf

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FockOrthogonalDecomposition
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Theorems.hex_98.hex_39.Thm_GlobalTheory_FockCompare_tauE_star
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.FockCompare
theorem _root_.solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) (a : Ainf D.host.F) :
    starRingEnd ℂ (θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E))) = θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E)) := by
  have h := hθ τ
  refine DenseRange.induction_on (NumberField.InfiniteAdeleRing.denseRange_algebraMap D.host.F) a
    (isClosed_eq (Complex.continuous_conj.comp h.2) h.2) fun f => ?_
  have e : (algebraMap D.host.F (Ainf D.host.F) f) ⊗ₜ[D.host.F] (1 : D.host.E) =
      (1 : Ainf D.host.F) ⊗ₜ[D.host.F] (algebraMap D.host.F D.host.E f) := by
    exact (Algebra.TensorProduct.includeLeft (R := D.host.F) (S := D.host.F) (A := Ainf D.host.F) (B := D.host.E)).commutes f |>.trans
      ((Algebra.TensorProduct.includeRight (R := D.host.F) (A := Ainf D.host.F) (B := D.host.E)).commutes f).symm
  erw [e, h.1, ← tauE_star]
  rw [(D.sp.cm.fixed _).2 ⟨f, rfl⟩]
end GlobalTheory.FockCompare
