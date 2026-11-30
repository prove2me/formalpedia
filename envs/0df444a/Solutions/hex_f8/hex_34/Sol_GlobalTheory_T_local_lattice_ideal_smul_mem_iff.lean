-- Prove2me | solution 1 for GlobalTheory.T.local_lattice_ideal_smul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:57.759975+00:00
-- url     : https://prove2.me/submissions/fe99c210-6f24-4203-ae40-c6f15bf71879

import Mathlib
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_24.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIffStatement
import Theorems.hex_5f.hex_a3.Thm_GlobalTheory_TamOne_IdealLoc_latLoc_smul_iff_of_frame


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
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (𝔞 : Ideal (𝓞 E)) (v : HeightOneSpectrum (𝓞 F)) (h : GL (Fin n) (Fv F v ⊗[F] E)), (∀ z : Fin n → Fv F v ⊗[F] E, z ∈ latLoc F L v ↔ ∀ i, (((h⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ z) i ∈ intLoc F E v) → ∀ z : Fin n → Fv F v ⊗[F] E, z ∈ latLoc F (𝔞 • L) v ↔ ∀ i, ∃ t ∈ 𝔞.map (intLocIncl (E := E) v), ((t : intLoc F E v) : Fv F v ⊗[F] E) = (((h⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ z) i := by
  first | exact @GlobalTheory.TamOne.IdealLoc.latLoc_smul_iff_of_frame | exact GlobalTheory.TamOne.IdealLoc.latLoc_smul_iff_of_frame | (intros; apply GlobalTheory.TamOne.IdealLoc.latLoc_smul_iff_of_frame <;> assumption)
end _root_.GlobalTheory.T
