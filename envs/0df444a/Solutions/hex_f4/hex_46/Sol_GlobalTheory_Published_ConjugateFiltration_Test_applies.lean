-- Prove2me | solution 1 for GlobalTheory.Published.ConjugateFiltration.Test.applies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:29.417262+00:00
-- url     : https://prove2.me/submissions/ae5be9ac-dd68-4376-8150-440570f0326f

import Mathlib
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_1b.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration_a8c1ce949d0820db
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_42.hex_af.Thm_GlobalTheory_LN_PelModel_exists_hyp
import Theorems.hex_a7.hex_0f.Thm_GlobalTheory_Published_PoincareDeRhamDuality_Test_exists_hyp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ConjugateFiltration GlobalTheory.Published.ConjugateFiltration.Test
variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (hR : (p : R) = 0)
include hR
namespace GlobalTheory.Published.ConjugateFiltration.Test
theorem _root_.solution (H : ConjugateFiltration) (D : DualAbelianScheme) (F : AbelianDeRham.Free)
    (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) :
    ∃ (B : Over (Sp R)) (_ : GrpObj B) (P : LB (A ⊗ B).left) (φ : HdR A →ₗ[R] HdR B →ₗ[R] R),
      GlobalTheory.AbDual.IsDual A B P ∧ GlobalTheory.AbDual.IsCorrForm (dp0 R) (𝟙 _) A B P φ ∧
      ∀ x ∈ (conjDR p R hR A).dualAnnihilator, ∀ y ∈ (conjDR p R hR B).dualAnnihilator, φ x y = 0 := by
  obtain ⟨B, _, P, φ, hB, hg', hP, hφ⟩ := PoincareDeRhamDuality.Test.exists_hyp R D F A g hA hg
  refine ⟨B, _, P, φ, hP, hφ, fun x hx y hy ↦ ?_⟩
  exact (H p R hR A g hA hg _ (frobMor p R hR A (cast_left p R hR A))).2.2.2 B hB hg' _
    (frobMor p R hR B (cast_left p R hR B)) P hP φ hφ x y
    (fun c ↦ (Submodule.mem_dualAnnihilator _).1 hx _ (Submodule.subset_span ⟨c, rfl⟩))
    (fun c ↦ (Submodule.mem_dualAnnihilator _).1 hy _ (Submodule.subset_span ⟨c, rfl⟩))
end GlobalTheory.Published.ConjugateFiltration.Test
