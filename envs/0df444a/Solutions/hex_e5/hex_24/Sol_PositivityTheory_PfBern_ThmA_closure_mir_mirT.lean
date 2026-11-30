-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.closure_mir_mirT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:45:04.853138+00:00
-- url     : https://prove2.me/submissions/fad4977e-f666-4874-8193-220acd7deed1

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Theorems.hex_5d.hex_3d.Thm_PositivityTheory_PfBern_ThmA_vecMul_eLast_ne_zero
import Theorems.hex_13.hex_f6.Thm_PositivityTheory_PfBern_ThmA_exists_row
import Theorems.hex_5c.hex_bb.Thm_Formalism_LogVandermondeBounds_StandardLattice_exists_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable (k : Type) [Field k]
variable {k}
namespace PositivityTheory.PfBern.ThmA
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    Subgroup.closure ((Mir k n : Set (GL (Fin (n + 1)) k)) ∪ MirT k n) = ⊤ := by
  set H := Subgroup.closure ((Mir k n : Set (GL (Fin (n + 1)) k)) ∪ MirT k n)
  have hP : Mir k n ≤ H := fun g hg => Subgroup.subset_closure (Or.inl hg)
  have hPT : MirT k n ≤ H := fun g hg => Subgroup.subset_closure (Or.inr hg)
  rw [eq_top_iff]
  intro g _
  obtain ⟨h, hH, hr⟩ := exists_row hn H hP hPT _ (vecMul_eLast_ne_zero g)
  have hgh : g * h⁻¹ ∈ Mir k n := by
    show vecMul (eLast k n) ((g * h⁻¹ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = eLast k n
    rw [Units.val_mul, ← vecMul_vecMul, ← hr, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      vecMul_one]
  have := mul_mem (hP hgh) hH
  rwa [inv_mul_cancel_right] at this
end PositivityTheory.PfBern.ThmA
