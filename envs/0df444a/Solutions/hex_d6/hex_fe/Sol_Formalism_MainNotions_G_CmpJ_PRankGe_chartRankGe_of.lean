-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PRankGe.chartRankGe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:25:50.901303+00:00
-- url     : https://prove2.me/submissions/4c22302e-d246-4072-98e5-7a4ca70ff6ea

import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Theorems.hex_07.hex_e2.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_finrank_le_of_cover
import Theorems.hex_68.hex_88.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_sum_le_finrank_FiB
import Theorems.hex_d0.hex_81.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_coverOf
import Theorems.hex_06.hex_9a.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_fiBPi
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PRankGe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Module Formalism.MainNotions.G.CmpJ.PCard
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
open Classical
namespace Formalism.MainNotions.G.CmpJ.PRankGe
theorem _root_.solution [IsFractionRing G.O G.Kf] (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) (H : ∀ β, S.Core e β)
    (hS : BlockRationalityField) (X : KAat.ChX S) (hI : InvLeOf S e) : ChartRankGe S := by
  intro β
  obtain ⟨rep, hok, hcov⟩ := coverOf H X β
  have hI' := hI hS H X β rep hok
  have : ∀ c, FiniteDimensional (Hc S β).Kf (InvK (Hc S β) (rep c).1 (rep c).2) := fun c => (hI' c).1
  calc finrank G.O (Hc S β).M ≤ ∑ c, finrank G.Kf (InvK (Hc S β) (rep c).1 (rep c).2) := finrank_le_of_cover (Hc S β) hcov this
    _ ≤ ∑ c, finrank ℂ (FiBc S β c) := Finset.sum_le_sum fun c _ => (hI' c).2
    _ ≤ finrank ℂ (FiB S β) := sum_le_finrank_FiB S β (fiBPi S β)
end Formalism.MainNotions.G.CmpJ.PRankGe
