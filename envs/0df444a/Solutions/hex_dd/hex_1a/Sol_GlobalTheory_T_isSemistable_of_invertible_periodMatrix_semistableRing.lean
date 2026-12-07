-- Prove2me | solution 1 for GlobalTheory.T.isSemistable_of_invertible_periodMatrix_semistableRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:40.400305+00:00
-- url     : https://prove2.me/submissions/7e04a416-b571-4c45-875a-04e647b5bb3d

import Mathlib
import Definitions.hex_a0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableOfInvertiblePeriodMatrixSemistableRi
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_a7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableOfInvertiblePeriodMatrixSemistableRiStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_9e.Thm_GlobalTheory_PMon_isSst_of_periodMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (b : Module.Basis n ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V) (Q : GL n (Bst P)), (∀ g : ↥(GK K), (LinearMap.toMatrix b b (ρ g)).map (algebraMap ℚ_[l] (Bst P)) * (Q : Matrix n n (Bst P)).map (actSt P (g : GQ l)) = Q) → IsSst P ρ := by
  first | exact @GlobalTheory.PMon.isSst_of_periodMatrix | exact GlobalTheory.PMon.isSst_of_periodMatrix | (intros; apply GlobalTheory.PMon.isSst_of_periodMatrix <;> assumption)
end _root_.GlobalTheory.T
