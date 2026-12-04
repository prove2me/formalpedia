-- Prove2me | solution 1 for Formalism.L2.Pj.tieRd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:32:06.993723+00:00
-- url     : https://prove2.me/submissions/f3020942-479f-497b-9a98-f2acb943720b

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
import Theorems.hex_8a.hex_98.Thm_Formalism_L2_Pj_evFr_of_mem
import Theorems.hex_6b.hex_54.Thm_Formalism_L2_Pj_thR_single
import Theorems.hex_49.hex_dd.Thm_P2M_Formalism_L2_Pj_isSec_zero__3872b18b3870
import Theorems.hex_3b.hex_e8.Thm_P2M_Formalism_L2_Pj_isSec_congr__63b976937f6e
import Theorems.hex_8a.hex_e4.Thm_Formalism_L2_Pj_wtF_wtZ
import Theorems.hex_75.hex_ba.Thm_Formalism_L2_Pj_rdRg_apply
import Theorems.hex_dd.hex_97.Thm_Formalism_L2_Pj_rd_homog
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {T : Top D}
namespace Formalism.L2.Pj
theorem _root_.solution (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z))
    {κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp} (hκ : KappaTie j hG κ) (hd : DTie h j hG d)
    (Z : Comp (T.Q.Xo j) T.Q.c) : TieRd1Props h hG d κ Z (rdData1 h hj hG d hκ hd Z) := by
  have hx0 := (dom_ne h hj hG hκ Z).some_mem
  refine ⟨fun G hGE f hf hfA => ?_, fun G f hf hfA hz => ?_, fun u F _ => valC_mem_Rg h hj hG Z u F,
    fun u hu => (show Even ((u.n : ℕ) : ℤ) by exact_mod_cast hu),
    fun u F hF x hx => ?_, fun u hu => wtF_wtZ (κ Z) (wtA u) u.n⟩
  · obtain ⟨g, hg, hrd, -⟩ := rd_homog h hj hG hκ Z hx0 hf hfA
    show ((T.U j T.σ₀).X (κ Z)).IsSec (wtF (κ Z) G) (rdRg h hj hG hκ Z hx0 ⟨f, hf⟩)
    rw [hrd]
    rcases secZ_cases hg with rfl | ⟨u, rfl, hs⟩
    · rw [map_zero]; exact isSec_zero' _ _
    · rw [wtF_wtZ]
      exact isSec_congr' _ (fun x hx => (evFr_of_mem h hj hx0 g hx).symm)
        ((h.unf j hj T.σ₀ T.good_σ₀).2.2.2.2.1 (wtA u) u.n (dom_wtA u) g hs (κ Z))
  · obtain ⟨g, hg, hrd, hfe⟩ := rd_homog h hj hG hκ Z hx0 hf hfA
    have hv : ∀ x ∈ ((T.U j T.σ₀).X (κ Z)).dom, rdU (T.U j T.σ₀) g (κ Z) x = 0 := fun x hx => by
      rw [← evFr_of_mem h hj hx0 g hx, ← hrd]; exact hz x hx
    have he : evC hG Z g = 0 := by
      rcases secZ_cases hg with rfl | ⟨u, -, hs⟩
      · exact (evCH h hj hG Z).map_zero
      · exact (hκ Z u g hs).2 hv
    rw [hfe, he, AddMonoidAlgebra.single_zero]
  · have hb0 : PsiC h hj hG Z ⟨_, Subring.subset_closure ⟨u, F, rfl⟩⟩ = valC hG (wtA u) u.n F.1 Z :=
      PsiZ_single h hj hG Z _ F.1
    have e : (⟨valC hG (wtA u) u.n F.1 Z, hF⟩ : RgR h hj hG Z) =
        ⟨PsiC h hj hG Z ⟨_, Subring.subset_closure ⟨u, F, rfl⟩⟩, by rw [hb0]; exact hF⟩ := Subtype.ext hb0.symm
    show rdRg h hj hG hκ Z hx0 ⟨_, hF⟩ x = _
    rw [e, rdRg_apply, thR_single, evFr_of_mem h hj hx0 _ hx]
    rfl
end Formalism.L2.Pj
