-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.prX_mulVec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:17.686868+00:00
-- url     : https://prove2.me/submissions/7a612d95-25d3-451e-bc69-ad234a83d53e

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_0e.hex_50.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution {Z W : Matrix (Fin n) (Fin r) A} {I : Set (Fin r)} {y : Fin n → A}
    (hy : ∀ i ∈ I, ((cT s W * J) *ᵥ y) i = 0) : prX s J Z W (ind I) *ᵥ y = 0 := by
  classical
  have : diagonal (ind I) *ᵥ ((cT s W * J) *ᵥ y) = 0 := by
    funext i
    rw [mulVec_diagonal, ind_apply]
    by_cases hi : i ∈ I
    · rw [hy i hi, mul_zero]; rfl
    · rw [if_neg hi, zero_mul]; rfl
  rw [prX, Matrix.mul_assoc (Z * diagonal _), ← mulVec_mulVec, ← mulVec_mulVec, this, mulVec_zero]
end GlobalTheory.CompanionTheory.LeviGen
