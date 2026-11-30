-- Prove2me | solution 1 for GlobalTheory.ZJ.KerSubgroup.Rel.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:34:53.614276+00:00
-- url     : https://prove2.me/submissions/d1544e55-b98c-4226-9e61-b893de813dc8

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_52.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosFieldStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorus
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.KerSubgroup
open SplitPull
namespace GlobalTheory.ZJ.KerSubgroup
namespace Rel
theorem _root_.solution {X Y Y' : Scheme.{0}} {C : Charts X} {a : {i // C.wt i = C.c₀}} {d : ℕ} {j : Fin d → C.I}
    {k₁ k₂ k₃ e : Y ⟶ X} (H : Rel C a j k₁ k₂ k₃ e) (p : Y' ⟶ Y) :
    Rel C a j (p ≫ k₁) (p ≫ k₂) (p ≫ k₃) (p ≫ e) := by
  obtain ⟨h₁, h₂, h₃, h, H₁, H₂⟩ := H
  have g : ∀ k : Y ⟶ X, ⊤ ≤ k ⁻¹ᵁ C.W a → ⊤ ≤ (p ≫ k) ⁻¹ᵁ C.W a := fun k h => p.preimage_mono h
  have key : ∀ (k : Y ⟶ X) (h : ⊤ ≤ k ⁻¹ᵁ C.W a) (l : C.I),
      ((p ≫ k).appLE _ ⊤ (g k h)).hom (C.r a l) = p.appTop.hom ((k.appLE _ ⊤ h).hom (C.r a l)) :=
    fun k h l => (appTop_appLE p k _ rfl _ h _ _).symm
  refine ⟨g _ h₁, g _ h₂, g _ h₃, g _ h, fun l hl => ?_, fun n => ?_⟩
  · rw [key _ h₁, key _ h₂, key _ h₃, key _ h, (H₁ l hl).1, (H₁ l hl).2.1, (H₁ l hl).2.2]
    exact ⟨rfl, rfl, rfl⟩
  · rw [key _ h₁, key _ h₂, key _ h₃, key _ h, ← map_mul, ← map_mul, H₂]
end Rel
end GlobalTheory.ZJ.KerSubgroup
