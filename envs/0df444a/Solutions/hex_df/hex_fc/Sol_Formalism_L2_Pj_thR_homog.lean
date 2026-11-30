-- Prove2me | solution 1 for Formalism.L2.Pj.thR_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:00:31.933463+00:00
-- url     : https://prove2.me/submissions/80774d10-db28-4517-9c41-d955a84d434d

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
import Theorems.hex_6b.hex_54.Thm_Formalism_L2_Pj_thR_single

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
variable {x₀ : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r} (hx0 : x₀ ∈ ((T.U j T.σ₀).X (κ Z)).dom)
include hκ
namespace Formalism.L2.Pj
theorem _root_.solution (b : AddMonoidAlgebra (T.R j) (WTZ D.host.E)) (hbS : b ∈ secSub T j) {G : WTZ D.host.E}
    (hb : PsiZ h hj hG Z b ∈ AG Z G) : thR h hj hx0 b = evFr h hj hx0 (b.coeff G) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
  have h1 : PsiZ h hj hG Z b = AddMonoidAlgebra.single G c := by
    rw [← hc, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have h2 : c = evC hG Z (b.coeff G) := by
    rw [← coeff_PsiZ h hj hG Z b G, h1, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hS : AddMonoidAlgebra.single G (b.coeff G) ∈ secSub T j := single_mem_secSub (hbS G)
  have h3 : PsiZ h hj hG Z (b - AddMonoidAlgebra.single G (b.coeff G)) = 0 := by
    rw [map_sub, PsiZ_single, h1, h2, sub_self]
  have h4 := thR_eq_zero h hj hG hκ Z hx0 _ (sub_mem hbS hS) h3
  rw [map_sub, thR_single, sub_eq_zero] at h4
  exact h4
end Formalism.L2.Pj
