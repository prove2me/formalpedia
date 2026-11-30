-- Prove2me | solution 1 for UpperTheory.V.Pa.Core.phSees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:10:25.53439+00:00
-- url     : https://prove2.me/submissions/406dbf42-5b6e-4942-8218-8a833a7a4ce0

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_c0.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_LamEqOfKer
import Definitions.hex_3c.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PhSees
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_28.hex_2f.Thm_UpperTheory_V_Pa_Core_dSees
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
private theorem sees_mono {n : ℕ} {R G : Type} [CommRing R] [Group G] (D : GDet n R G) (V V' : Subgroup G)
    [V.Normal] [V'.Normal] (h : V' ≤ V) (I : Ideal R) (hV : Sees D V I) : Sees D V' I := by
  intro i x y hxy
  apply hV i x y
  have h' : V' ≤ V.comap (MonoidHom.id G) := fun g hg => h hg
  have key : ∀ z : MonoidAlgebra R G, MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' V) z =
      MonoidAlgebra.mapDomainRingHom R (QuotientGroup.map V' V (MonoidHom.id G) h')
        (MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' V') z) := by
    intro z
    simp only [MonoidAlgebra.mapDomainRingHom_apply]
    apply MonoidAlgebra.coeff_injective
    simp only [MonoidAlgebra.coeff_mapDomain]
    rw [← Finsupp.mapDomain_comp]
    rfl
  rw [key, key, hxy]
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
namespace UpperTheory.V.Pa.Core
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (r : Resid G0.frame O n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (u : Pair r B) (J : Ideal B) (D : ℕ) (A : TWAut u J Unit D T) (W : RRObj Λ A) (j : ℕ), ∃ V : OpenNormalSubgroup Λ.Ph, V.toSubgroup ≤ Ph0 Λ ∧ Sees W.t.D (V.toSubgroup.subgroupOf (Ph0 Λ)) (maximalIdeal W.R ^ j) := by
  intro l _ L G0 T Λ n O _ _ _ _ _ r B _ _ _ u J D A W j
  letI := W.ring
  letI := W.alg
  haveI := W.co
  obtain ⟨V, hV⟩ := dSees n W.R (Ph0 Λ) W.t.D (maximalIdeal W.R) W.t.cont j
  have hUo : IsOpen (Subtype.val '' (V : Set (Ph0 Λ))) :=
    (Λ.Ph0_open).isOpenMap_subtype_val _ V.toOpenSubgroup.isOpen
  have h1U : (1 : Λ.Ph) ∈ Subtype.val '' (V : Set (Ph0 Λ)) := ⟨1, V.one_mem, rfl⟩
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  have hHle : H.toSubgroup ≤ Ph0 Λ := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := hH hg
    exact x.2
  refine ⟨H, hHle, ?_⟩
  refine sees_mono W.t.D _ _ ?_ _ hV
  intro x hx
  rw [Subgroup.mem_subgroupOf] at hx
  obtain ⟨y, hy, hxy⟩ := hH hx
  have hyx : y = x := Subtype.ext hxy
  rw [← hyx]
  exact hy
end UpperTheory.V.Pa.Core
