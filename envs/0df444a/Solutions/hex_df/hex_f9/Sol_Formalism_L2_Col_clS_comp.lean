-- Prove2me | solution 1 for Formalism.L2.Col.clS_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:25.736674+00:00
-- url     : https://prove2.me/submissions/0a787d1f-6bb8-47d0-8222-10eacbc101c1

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_26.hex_c9.Thm_Formalism_L2_Col_clS_ext
import Theorems.hex_5c.hex_6e.Thm_Formalism_L2_Col_clS_single_eN
import Theorems.hex_a9.hex_f9.Thm_Formalism_L2_Col_free_point_column_formula
import Theorems.hex_92.hex_42.Thm_Formalism_L2_Col_clS_entry
import Theorems.hex_f0.hex_d3.Thm_Formalism_L2_Col_free_point_embedding
import Theorems.hex_d7.hex_b7.Thm_Formalism_L2_Col_free_point_later_column
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_14.hex_52.Thm_Formalism_L2_Col_ciEN
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))} {g : Sp E n' ≃ₗ[E] Sp E n'} (hr : Loc.R1cond E n' (c + 1) r)
    (hg : ∀ x, r (Loc.inX E n' (c + 1) x) = Loc.inX E n' (c + 1) (g x)) (y : HomE E n' n) (t : Loc.FC n' (c + 1) n c → E) :
    Loc.xx1 y t ∘ₗ r.toLinearMap = Loc.xx1 (y ∘ₗ g.toLinearMap) (freeCoordinatesTransform y r t) := by
  refine clS_ext fun s l => ?_
  by_cases hs : s.1 < n'
  · show Loc.xx1 y t (r (Pi.single s 1)) l = _
    rw [clS_single_eN, ciEN hs, hg, free_point_embedding, free_point_embedding]
    rfl
  · rw [free_point_column_formula (y ∘ₗ g.toLinearMap)]
    split_ifs with hf
    · rfl
    · have hsl := s.2
      rw [clS_entry _ hr s (by omega) l, free_point_column_formula, dif_neg hf]
      have hb : PI.UnfoldEquiv.UnitaryGroupMassFormula.base y l s = PI.UnfoldEquiv.UnitaryGroupMassFormula.base (y ∘ₗ g.toLinearMap) l s := by
        unfold PI.UnfoldEquiv.UnitaryGroupMassFormula.base
        rw [dif_neg hs, dif_neg hs]
      rw [hb, add_eq_left]
      refine Finset.sum_eq_zero fun s' _ => ?_
      split_ifs with h1
      · by_cases h0 : s.1 = n'
        · have e : r (Pi.single s 1) = Pi.single s 1 := by
            rw [clS_single_eN, h0]
            exact hr.2.1
          rw [e, Pi.single_apply, if_neg (fun h' => by rw [h'] at h1; exact lt_irrefl _ h1), zero_mul]
        · have hfl : n ≤ l.1 ∧ s.1 - n' ≤ l.1 - n := by
            unfold Loc.IsFree at hf
            omega
          rw [free_point_later_column y t l s' hfl.1 (by omega), if_neg (by omega), mul_zero]
      · rfl
end Formalism.L2.Col
