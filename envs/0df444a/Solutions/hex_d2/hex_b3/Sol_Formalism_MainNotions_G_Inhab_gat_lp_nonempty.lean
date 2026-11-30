-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.gat_lp_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:35.506444+00:00
-- url     : https://prove2.me/submissions/71b69c97-1ce0-4414-9adf-26f244a67c91

import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
import Definitions.hex_64.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPb
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Theorems.hex_41.hex_94.Thm_Formalism_MainNotions_G_Inhab_lpprime_zero
import Theorems.hex_00.hex_e5.Thm_Formalism_L2_G_settingStd
import Theorems.hex_43.hex_e7.Thm_Formalism_MainNotions_G_Inhab_exists_integral_nonzero_form
import Theorems.hex_62.hex_f5.Thm_Formalism_MainNotions_G_Inhab_level1_finClasses
import Theorems.hex_19.hex_b4.Thm_Formalism_MainNotions_G_Inhab_level1_trivStab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (n' : ℕ) (h2 : 2 ≤ n') (he : Even n') :
    ∃ G : GAtP p, 1 ≤ G.P.nV ∧ G.P.r = 1 ∧ G.TrivStab ∧ G.FinClasses ∧ G.Mna ≠ ⊥ ∧
      ∀ v, UnramifiedQuadraticSetting p (G.P.n' v) (G.P.W v) (G.P.Qq v) G.O G.Kf (G.P.ι v) (G.P.σ v) (G.P.j v) G.P.w ∧
        LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r
          (G.P.lam0 v) 0 0 0 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hS := Formalism.L2.G.settingStd p n' h5 h2 he
  have h := hS.1
  obtain ⟨F, -, h2, h3⟩ := exists_integral_nonzero_form h
  refine ⟨gat1 h, le_rfl, rfl, fun _ => level1_trivStab h, fun _ => level1_finClasses h, ?_,
    fun _ => ⟨hS, lpprime_zero h⟩⟩
  intro hb; rw [hb] at h2; exact h3 ((Submodule.mem_bot _).1 h2)
end Formalism.MainNotions.G.Inhab
