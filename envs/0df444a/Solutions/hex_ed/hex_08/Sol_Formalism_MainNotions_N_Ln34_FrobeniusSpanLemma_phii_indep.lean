-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phii_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:04:52.29142+00:00
-- url     : https://prove2.me/submissions/413c4a69-1577-4c3b-9887-7775c4103fb5

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_a9.hex_ee.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phii_step
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_82.hex_79.Thm_Formalism_MainNotions_LiftingTheory_phii_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {O : Type} [CommRing O]
namespace Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
theorem _root_.solution (p : ℕ) (hp : p.Prime) [IsHausdorff (Ideal.span {((p : ℕ) : O)}) O]
    (φ : PowerSeries O →ₐ[O] PowerSeries O) (hφ : φ PowerSeries.X = (1 + PowerSeries.X) ^ p - 1)
    (a : Fin p → PowerSeries O) (h : ∑ k : Fin p, PowerSeries.X ^ (k : ℕ) * φ (a k) = 0) :
    ∀ k, a k = 0 := by
  have key : ∀ (m : ℕ) (a : Fin p → PowerSeries O),
      ∑ k : Fin p, PowerSeries.X ^ (k : ℕ) * φ (a k) = 0 → ∀ k, PowerSeries.coeff m (a k) = 0 := by
    intro m
    induction m with
    | zero =>
      intro a h k
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (phii_step p hp φ hφ a h).1 k
    | succ m ih =>
      intro a h k
      have := ih _ (phii_step p hp φ hφ a h).2 k
      rwa [PowerSeries.coeff_mk] at this
  intro k
  ext m
  rw [map_zero]
  exact key m a h k
end Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
