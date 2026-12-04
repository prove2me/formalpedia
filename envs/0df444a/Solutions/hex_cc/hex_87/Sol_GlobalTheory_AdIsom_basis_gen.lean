-- Prove2me | solution 1 for GlobalTheory.AdIsom.basis_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:58:08.179211+00:00
-- url     : https://prove2.me/submissions/f7e23ab8-bc11-4425-b9cf-1127c717ecb1

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
open Formalism.UG
variable {A : Type} [CommRing A]
namespace GlobalTheory.AdIsom
theorem _root_.solution (S : Subring A) {n : ℕ} {e : A} (he : e * e = e) (heS : e ∈ S) (β : GL (Fin n) A) (y : Fin n → A) :
    ((∀ i, ((β⁻¹).val *ᵥ y) i ∈ S) ∧ e • y = y) ↔ ∃ c : Fin n → S, y = (e • β.val) *ᵥ fun i => (c i : A) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨_, h1 i⟩, ?_⟩
    change y = (e • β.val) *ᵥ ((β⁻¹).val *ᵥ y)
    rw [smul_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, h2]
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => ?_, by rw [← smul_mulVec, smul_smul, he]⟩
    rw [smul_mulVec, mulVec_smul, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact mul_mem heS (c i).2
end GlobalTheory.AdIsom
