-- Prove2me | solution 1 for PositivityTheory.LocInh.tied_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:19.360301+00:00
-- url     : https://prove2.me/submissions/1ea97c1c-5b19-4e2a-9142-7619652b8278

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_0d.hex_03.Thm_PositivityTheory_LocInh_tiedA_fil_iff
import Theorems.hex_d0.hex_7a.Thm_PositivityTheory_LocInh_tiedA_inv
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr
import Theorems.hex_8c.hex_0d.Thm_P2M_PositivityTheory_LocInh_filq__D____aa69f55ad8c2
import Theorems.hex_e6.hex_50.Thm_PositivityTheory_LocInh_tie_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
namespace PositivityTheory.LocInh
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P),
    LocTied6 l P AI → (∀ K : FinExt l, P.ιB (AI.ιA AI.μ) - P.ιB P.tB ∈ (P.PD K).Fil 2) ∧
    (∀ K : FinExt l, ∃ u ∈ (P.PD K).Fil 0, P.ιB (AI.ιA AI.π₁) * u = 1) ∧
    ∀ (K : FinExt l) (a : ℤ) (x : P.R.BdR),
      x ∈ (P.PD K).Fil (a + 1) ↔ ∃ y ∈ (P.PD K).Fil a, x = P.ιB P.tB * y := by
  intro l _ P AI T
  refine ⟨fun K => (tiedA_fil_iff P _ K _ _).1 (thetaL T).t_μ,
    fun K => tiedA_inv T K (tie_a T AI.π₁) ?_, fun K a x => ?_⟩
  · rw [filq_θD_π₁, sub_ne_zero]
    exact fun h => AI.ζ_one (Subtype.ext h)
  · refine (tiedA_fil_iff P K _ _ _).trans (((thetaL T).fil_succ_iff_mul_t a x).trans ?_)
    exact exists_congr fun y => and_congr_left fun _ => tiedA_fil_iff P _ K _ _
end PositivityTheory.LocInh
