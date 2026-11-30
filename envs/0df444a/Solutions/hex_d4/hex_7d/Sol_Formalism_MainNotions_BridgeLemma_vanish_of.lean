-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.vanish_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:09.242739+00:00
-- url     : https://prove2.me/submissions/6e841eb9-cf1c-4d83-a716-4df067f18cd2

import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
import Definitions.hex_40.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfLocalModelsApprox
import Theorems.hex_34.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_loc_step
import Theorems.hex_48.hex_e0.Thm_Formalism_MainNotions_BridgeLemma_locK_cast
import Theorems.hex_5d.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_localCondition_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (hd : ∀ p, IsDiffGen δ p) (h1 : adm1 D) (m s : ℕ) (hs : 1 ≤ s)
    (hms : m + s ≤ D.R.rS + 1) (hne : ¬ (m + s = D.R.rS + 1 ∧ s = 1)) (T T' : ℕ) (hfin : Gfin δ M T T')
    (h h' : Point D.host.E m) (t t' : D.host.E) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hK : Kglob δ M T T' (m + s) (ptApp h t ht s hs) (ptApp h' t' ht' s hs) ≠ 0) :
    t⁻¹ - t'⁻¹ ∈ LaP (D := D) (nu D.R.rS (m + 1) (m + s)) s ∧ (m + s = D.R.rS + 1 → s = 1 → t = t') := by
  refine ⟨?_, fun e1 e2 => absurd ⟨e1, e2⟩ hne⟩
  rw [localCondition_iff δ M hA hd]
  intro p
  refine loc_step δ M hA h1 m s hs hne T T' h h' t t' ht ht' p ?_
  intro h0
  apply hK
  unfold Kglob
  by_cases e : m + s = D.R.rS + 1
  · rw [dif_pos e]
    unfold KtopG
    split_ifs
    · refine finprod_eq_zero _ p ?_ (hfin.2.2.2 _ _)
      unfold KtopP
      rw [locK_cast, h0, mul_zero, zero_mul]
    · rfl
  · rw [dif_neg e]
    exact finprod_eq_zero _ p h0 (hfin.1 _ _ _ hms)
end Formalism.MainNotions.BridgeLemma
