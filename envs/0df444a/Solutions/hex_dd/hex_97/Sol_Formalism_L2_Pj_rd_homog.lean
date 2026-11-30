-- Prove2me | solution 1 for Formalism.L2.Pj.rd_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:07:11.881169+00:00
-- url     : https://prove2.me/submissions/b5c116d7-ca99-412f-96be-08892bc79fcd

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
import Theorems.hex_df.hex_fc.Thm_Formalism_L2_Pj_thR_homog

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
variable (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  {κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp} (hκ : KappaTie j hG κ) (Z : Comp (T.Q.Xo j) T.Q.c)
  {x₀ : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r} (hx0 : x₀ ∈ ((T.U j T.σ₀).X (κ Z)).dom)
namespace Formalism.L2.Pj
theorem _root_.solution {G : WTZ D.host.E} {f : AC Z} (hf : f ∈ RgR h hj hG Z) (hfA : f ∈ AG Z G) :
    ∃ g ∈ secZ T j G, rdRg h hj hG hκ Z hx0 ⟨f, hf⟩ = evFr h hj hx0 g ∧
      f = AddMonoidAlgebra.single G (evC hG Z g) := by
  have hPb : PsiZ h hj hG Z (preR h hj hG Z ⟨f, hf⟩).1 = f := preR_spec h hj hG Z ⟨f, hf⟩
  have hbS : (preR h hj hG Z ⟨f, hf⟩).1 ∈ secSub T j := closure_le_secSub h j (preR h hj hG Z ⟨f, hf⟩).2
  refine ⟨(preR h hj hG Z ⟨f, hf⟩).1.coeff G, hbS G, ?_, ?_⟩
  · show thR h hj hx0 (preR h hj hG Z ⟨f, hf⟩).1 = _
    exact thR_homog h hj hG hκ Z hx0 _ hbS (by rw [hPb]; exact hfA)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfA
    have h1 : f = AddMonoidAlgebra.single G c := by
      rw [← hc, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have h2 : f.coeff G = evC hG Z ((preR h hj hG Z ⟨f, hf⟩).1.coeff G) := by
      rw [← coeff_PsiZ h hj hG Z, hPb]
    have h3 : c = evC hG Z ((preR h hj hG Z ⟨f, hf⟩).1.coeff G) := by
      rw [← h2, h1, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [h3] at h1
    exact h1
end Formalism.L2.Pj
