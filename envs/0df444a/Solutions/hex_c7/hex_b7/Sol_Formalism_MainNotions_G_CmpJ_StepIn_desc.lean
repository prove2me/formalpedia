-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:33:34.562408+00:00
-- url     : https://prove2.me/submissions/eca648c5-267f-4ee2-96b2-0302156b88b7

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
import Theorems.hex_71.hex_c6.Thm_Formalism_MainNotions_G_CmpJ_StepIn_Core_iw_eq
import Theorems.hex_c6.hex_94.Thm_Formalism_MainNotions_G_CmpJ_StepIn_Core_posCompat
import Theorems.hex_78.hex_58.Thm_Formalism_MainNotions_G_CmpJ_StepIn_Core_actE
import Theorems.hex_8d.hex_49.Thm_Formalism_MainNotions_G_CmpJ_StepIn_Core_chiRatG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1b.hex_33.Thm_Formalism_L2_G_Cmp_mRatSpan_of_rat_inv
import Theorems.hex_7f.hex_b1.Thm_Formalism_L2_G_Cmp_ratBasis_of
import Theorems.hex_b8.hex_e3.Thm_Formalism_L2_G_Cmp_ratLev_of
import Theorems.hex_06.hex_3a.Thm_Formalism_L2_G_Cmp_ratTup_of_weak
import Theorems.hex_1b.hex_92.Thm_Formalism_L2_G_weak_of_locAt
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} {S : StepIn M i hi G}
open Formalism.MainNotions.G.CmpJ.StepIn
namespace Formalism.MainNotions.G.CmpJ.StepIn
theorem _root_.solution [IsFractionRing G.O G.Kf] (e : D.what₂.LL →+* G.Kf) (H : ∀ β, S.Core e β) (hF : ∀ β, S.IwF β)
    (pw : HeightOneSpectrum (𝓞 D.what₂.LL))
    (hσ : ∀ x : D.what₂.LL, pw.valuation D.what₂.LL x ≤ 1 ↔ e x ∈ Set.range (algebraMap G.O G.Kf)) (hfin : G.FinClasses) :
    MRatSpan G.P G.comp e G.M := by
  by_cases hne : Nonempty S.Ch
  · obtain ⟨β0⟩ := hne
    have hA : ActE G (S.loc β0).iw := by
      intro c γ
      obtain ⟨⟨β, a⟩, rfl⟩ := S.eC.surjective c
      obtain ⟨g, hg⟩ := (H β).actE a γ
      refine ⟨g, fun v => ?_⟩
      have h1 : (S.loc β).iw v = (S.loc β0).iw v := RingHom.ext fun x => (H β).iw_eq (H β0) v x
      rw [← h1]
      exact hg v
    have hC : ChiRat G e := by
      intro c γ
      obtain ⟨⟨β, a⟩, rfl⟩ := S.eC.surjective c
      exact (H β).chiRatG a γ
    have hW : WeakApprox G (S.loc β0).iw := weak_of_locAt (S.charts.gat β0) (S.loc β0) (hF β0) (H β0).int
    exact mRatSpan_of_rat_inv G e pw hσ hfin (ratLev_of G e (S.loc β0).iw _ (H β0).posCompat hA hC)
      (ratBasis_of G e (S.loc β0).iw _ (H β0).posCompat (ratTup_of_weak G (S.loc β0).iw hW))
  · have hE : IsEmpty G.comp := ⟨fun c => hne ⟨(S.eC.symm c).1⟩⟩
    have hs : Subsingleton (FnP G.P G.comp) := ⟨fun a b => funext fun c => (hE.false c).elim⟩
    unfold MRatSpan
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
end Formalism.MainNotions.G.CmpJ.StepIn
