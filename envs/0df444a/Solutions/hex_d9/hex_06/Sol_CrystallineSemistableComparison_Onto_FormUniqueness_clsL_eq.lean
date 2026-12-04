-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.clsL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:40:08.143516+00:00
-- url     : https://prove2.me/submissions/2f0a24f9-dcd1-45ac-aac8-d303caecd2c6

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_34.hex_9b.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_InF_zero
import Theorems.hex_6c.hex_12.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_czdiff_mem
import Theorems.hex_81.hex_ad.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_Fm_diff
import Theorems.hex_93.hex_57.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_InF_anti
import Theorems.hex_7c.hex_fa.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_mkC_congr
import Theorems.hex_7a.hex_c8.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_mkC_sub
import Theorems.hex_01.hex_0f.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_mkC_add
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}
namespace CrystallineSemistableComparison.Onto.FormUniqueness
theorem _root_.solution (Λ Λ' : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V) :
    clsL q V Λ g₀ g = clsL q V Λ' g₀ g := by
  unfold clsL
  rw [(CrystallineSemistableComparison.P.cls_surj (CH.cx (SqF q V a)) a).2.2.1]
  cases a with
  | zero =>
    have h1 : InF q V 1 (FL q V Λ g₀ g - FL q V Λ' g₀ g) := czdiff_mem (isL Λ' g₀) (isL Λ g₀)
    rw [← mkC_sub, mkC_eq_zero _ _ h1]
    exact zero_mem _
  | succ m =>
    obtain ⟨h, r, e, hh, hr⟩ := Fm_diff (cz fun T => Λ'.v T g₀) (cz fun T => Λ.v T g₀)
      (czdiff_mem (isL Λ' g₀) (isL Λ g₀)) (dcz_mem (isL Λ g₀)) m (fun j => cz fun T => Λ'.v T (g j))
      (fun j => cz fun T => Λ.v T (g j)) (fun j => dcz_mem (isL Λ' (g j))) (fun j => dcz_mem (isL Λ (g j)))
      (fun j => czdiff_mem (isL Λ' (g j)) (isL Λ (g j)))
    have key : mkC (FL q V Λ g₀ g) (FL_mem Λ g₀ g) - mkC (FL q V Λ' g₀ g) (FL_mem Λ' g₀ g) =
        d (SqF q V (m + 1)) m (mkC h hh) := by
      rw [← mkC_sub, mkC_congr e ((FL_mem Λ g₀ g).sub (FL_mem Λ' g₀ g)) (hh.cob.add (InF.anti (by omega) hr)),
        mkC_add (d _ m h) r hh.cob (InF.anti (by omega) hr),
        mkC_eq_zero r (InF.anti (by omega) hr) hr, add_zero, d_mkC]
    rw [key]
    exact ⟨mkC h hh, rfl⟩
end CrystallineSemistableComparison.Onto.FormUniqueness
