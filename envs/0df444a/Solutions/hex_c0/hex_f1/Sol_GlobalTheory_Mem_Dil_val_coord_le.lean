-- Prove2me | solution 1 for GlobalTheory.Mem.Dil.val_coord_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:09:38.717857+00:00
-- url     : https://prove2.me/submissions/0c0b2658-2f00-4af5-b28a-7a6ee30cf372

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_68.hex_36.Thm_GlobalTheory_Mem_Dil_psi_inclE
import Theorems.hex_6a.hex_3d.Thm_GlobalTheory_Mem_Dil_mem_intV_iff
import Theorems.hex_52.hex_08.Thm_GlobalTheory_Mem_Dil_val_eq_one
import Theorems.hex_43.hex_9f.Thm_GlobalTheory_Mem_Dil_coord_of_mem
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)
namespace GlobalTheory.Mem.Dil
theorem _root_.solution (hLb : IsBase S π) (hP : P.under (𝓞 F) = v) (h3 : π ∉ (conjPrime₂ P).asIdeal)
    {s : Fin n → E ⊗[F] v.adicCompletion F}
    (hs : s ∈ latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb))) (j : Fin n) :
    Valued.v (psi v P hP (s j)) ≤ 1 := by
  have h := coord_of_mem (v := v) hLb hs j
  by_cases hj : j.1 + 1 = n
  · have h4 := (mem_intV_iff v _).1 (h.2 hj) P hP
    have h5 : cO E π ∉ P.asIdeal := h3
    rw [map_mul, psi_inclE, map_mul, ← algebraMap_cO, val_eq_one h5, one_mul] at h4
    exact h4
  · exact (mem_intV_iff v _).1 (h.1 hj) P hP
end GlobalTheory.Mem.Dil
