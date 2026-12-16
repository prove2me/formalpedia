-- Prove2me | solution 1 for GlobalTheory.SiegelTor.eq_zero_iff_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:41:28.160481+00:00
-- url     : https://prove2.me/submissions/6737b770-3334-474e-a415-ca2c3375ef4d

import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_a6.hex_ee.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__EqZeroIffSubsingleton_b2bcc44c826ba9bb
import Theorems.hex_51.hex_12.Thm_GlobalTheory_SiegelTor_IsRelParam_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_b7.hex_7f.Thm_GlobalTheory_PolFan_IsCone_linearIndependent
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_7e.hex_43.Thm_GlobalTheory_Toroidal_IsMonomial_exists_pos
import Theorems.hex_48.hex_a7.Thm_GlobalTheory_Toroidal_IsPartOfBasis_linearIndependent
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegelTor
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {m : ℕ}
namespace GlobalTheory.SiegelTor
theorem _root_.solution {φ : InvFun ℤ} (D : DegData R (maximalIdeal R)) {r : Fin m → R}
    {γ : Fin m → LinearMap.BilinForm ℤ D.toPre.X} (hγ : IsCone id φ γ) {c : ℤ}
    (hm : IsMonomial D.toPre r fun i => c • γ i) : m = 0 ↔ Subsingleton D.toPre.X := by
  refine ⟨fun h0 => ⟨fun y z => sub_eq_zero.1 (by_contra fun hy => ?_)⟩, fun h => by_contra fun h0 => ?_⟩
  · obtain ⟨i, -⟩ := hm.exists_pos (maximalIdeal.isMaximal R).ne_top hy
    exact absurd i.2 (by omega)
  · exact hγ.linearIndependent.ne_zero ⟨0, Nat.pos_of_ne_zero h0⟩ (Subsingleton.elim _ _)
end GlobalTheory.SiegelTor
