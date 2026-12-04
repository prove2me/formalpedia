-- Prove2me | solution 1 for GlobalTheory.GKClosure.isKStableOn_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:55:30.163601+00:00
-- url     : https://prove2.me/submissions/867d1986-ef66-4829-b890-ded215698f59

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_0e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFiniteStatement
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplement
import Definitions.hex_fa.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtension
import Definitions.hex_0e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClosureGKSubmodule
import Theorems.hex_ed.hex_1a.Thm_GlobalTheory_GKClosure_conjTranspose_mem_Kset
import Theorems.hex_6c.hex_3b.Thm_GlobalTheory_GKModule_mem_UJset_of_mem_Kset
import Theorems.hex_38.hex_f0.Thm_GlobalTheory_KPerp_inner_map_map_of_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.GKClosure
open GlobalTheory.MatrixCoeffAgree
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.GKClosure
theorem _root_.solution (hπ : IsAdmRep ε π) {Y : Submodule ℂ H} (hY : IsKStableOn ε π Y) :
    IsKStableOn ε π Yᗮ := by
  intro k hk u hu
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hk' := conjTranspose_mem_Kset hk
  have h1 : π k (π kᴴ y) = y := by
    have := hπ.1.2 k (mem_UJset_of_mem_Kset hk) kᴴ (mem_UJset_of_mem_Kset hk')
    rw [show k * kᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hk.1, hπ.1.1] at this
    exact (congrArg (fun A : H →L[ℂ] H => A y) this).symm
  rw [← h1, GlobalTheory.KPerp.inner_map_map_of_norm (hπ.2.2.1 k hk)]
  exact Submodule.inner_right_of_mem_orthogonal (hY _ hk' y hy) hu
end GlobalTheory.GKClosure
