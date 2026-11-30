-- Prove2me | solution 1 for GlobalTheory.AdelicU.htInf_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:57:42.987405+00:00
-- url     : https://prove2.me/submissions/08e5524b-cc9a-4b11-a993-d70ad9983751

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.AdelicU
theorem _root_.solution (w : InfinitePlace F) (g : GAd σ J) :
    htInf F w (matHom _ σ J (projArch σ J w g)) ≤ height σ J g :=
  (Finset.single_le_prod' (f := fun w => htInf F w (matHom _ σ J (projArch σ J w g)))
    (fun _ _ => one_le_htOf _ _) (Finset.mem_univ w)).trans
    (le_mul_of_one_le_right' (one_le_finprod' fun _ => one_le_htOf _ _))
end GlobalTheory.AdelicU
