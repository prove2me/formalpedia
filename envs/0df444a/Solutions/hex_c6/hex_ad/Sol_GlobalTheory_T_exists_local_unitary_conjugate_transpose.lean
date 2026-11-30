-- Prove2me | solution 1 for GlobalTheory.T.exists_local_unitary_conjugate_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:19.558245+00:00
-- url     : https://prove2.me/submissions/cbc79b32-261d-4767-b16b-f3eb3a35f0d4

import Mathlib
import Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTransposeStatement
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_TamOne_exists_orthonormal_frame_latLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), Unr E → SelfDualLat G Λ → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ h : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E), Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E)) (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) * JR (F := maximalRealSubfield E) (Fv (maximalRealSubfield E) v) Gᵀ * (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) = 1 ∧ ∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) Λ v ↔ ∀ i, (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i ∈ intLoc (maximalRealSubfield E) E v := by
  first | exact @GlobalTheory.TamOne.exists_orthonormal_frame_latLoc | exact GlobalTheory.TamOne.exists_orthonormal_frame_latLoc | (intros; apply GlobalTheory.TamOne.exists_orthonormal_frame_latLoc <;> assumption)
end _root_.GlobalTheory.T
