-- Prove2me | solution 1 for GlobalTheory.OneBasis.TraitDescent.lin_iff_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:29:13.108747+00:00
-- url     : https://prove2.me/submissions/774eb143-9e5a-4626-886a-33d103f93f0b

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_dc.hex_f9.Thm_P2M_GlobalTheory_FieldBaseChange_sval_sum__11871ebd81a9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ) {R R' : Type} [CommRing R] [CommRing R']
variable {G L N} (hL : L.IsLB)
include hL
namespace GlobalTheory.OneBasis.TraitDescent
theorem _root_.solution {T : Over Z} {χ' : Sp R' ⟶ Z} (h : Over.mk χ' ⟶ T) {n : ℕ} (b : Fin n → LB.Sec (LPow G L (N : ℤ) T))
    (t : Fin n → Sc G L N χ') (ht : ∀ i y J, Good L y J → sval (t i) (𝟙 _) y J =
      sval (L := L) (φ := fun _ : Fin 1 => (snd T G).left) (ε := fun _ => (N : ℤ)) (b i) (h ▷ G).left y J)
    (c : Fin n → R') (s : Sc G L N χ') : Lin G L N h b (fun i => fnR (c i)) s ↔ s = ∑ i, c i • t i := by
  have e : ∀ y J, Good L y J → sval (∑ i, c i • t i : Sc G L N χ') (𝟙 _) y J = ∑ i, gs (str G χ') y ⊤ (fnR (c i)) *
      sval (L := L) (φ := fun _ : Fin 1 => (snd T G).left) (ε := fun _ => (N : ℤ)) (b i) (h ▷ G).left y J :=
    fun y J hJ => by
      rw [sval_sum' hJ]
      exact Finset.sum_congr rfl fun i _ => by rw [sval_smul' hJ, ht i y J hJ, Category.id_comp]; rfl
  exact ⟨fun H => sec_ext' hL fun y J hJ => (H y J hJ).trans (e y J hJ).symm,
    fun H y J hJ => H ▸ e y J hJ⟩
end GlobalTheory.OneBasis.TraitDescent
