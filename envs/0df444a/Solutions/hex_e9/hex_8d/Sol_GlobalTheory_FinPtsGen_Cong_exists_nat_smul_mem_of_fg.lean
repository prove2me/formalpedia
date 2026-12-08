-- Prove2me | solution 1 for GlobalTheory.FinPtsGen.Cong.exists_nat_smul_mem_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:42:54.250969+00:00
-- url     : https://prove2.me/submissions/8482650e-65b3-4e56-a50b-f8764c52313c

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_4a.hex_a8.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_exists_nat_smul_memL
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.FinPtsGen GlobalTheory.FinPtsGen.Cong
namespace GlobalTheory.FinPtsGen.Cong
theorem _root_.solution {E : Type} [Field E] [NumberField E] {n : ℕ}
    (Λ Q : Submodule (𝓞 E) (Fin n → E)) (hspan : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) (hQ : Q.FG) :
    ∃ d : ℕ, 0 < d ∧ ∀ q ∈ Q, d • q ∈ Λ := by
  classical
  obtain ⟨s, rfl⟩ := hQ
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun q hq => ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hq
    subst hq
    rw [smul_zero]
    exact zero_mem _
  | insert a s _ ih =>
    obtain ⟨d, hd, hds⟩ := ih
    obtain ⟨e, he, hea⟩ := Formalism.MainNotions.LatticeGluingRadicals.j_exists_nat_smul_memL Λ (x := a) (by rw [hspan]; trivial)
    refine ⟨e * d, Nat.mul_pos he hd, fun q hq => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hq
    obtain ⟨o, z, hz, rfl⟩ := hq
    rw [smul_add]
    refine add_mem ?_ ?_
    · have h1 : (e * d) • (o • a) = o • (d • (e • a)) := by
        rw [← mul_smul, mul_comm d e, smul_comm]
      rw [h1]
      exact Λ.smul_mem o (nsmul_mem hea d)
    · rw [mul_smul]
      exact nsmul_mem (hds z hz) e
end GlobalTheory.FinPtsGen.Cong
