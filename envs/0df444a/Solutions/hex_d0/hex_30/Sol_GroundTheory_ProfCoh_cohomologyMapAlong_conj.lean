-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:44.920223+00:00
-- url     : https://prove2.me/submissions/2e006159-09ef-4716-bdeb-a3c6132184fa

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_5c.hex_e8.Thm_GroundTheory_ProfCoh_cohomologyInnerConj_eq_id
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A] {φ φ' : H →* G}
    (hφ : Continuous φ) (hφ' : Continuous φ') (g : G) (h : ∀ x, φ' x = g⁻¹ * φ x * g)
    [IsDiscreteRep (Rep.res φ A)] [IsDiscreteRep (Rep.res φ' A)] (n : ℕ) :
    cohomologyMapAlong φ' hφ' (𝟙 _) n =
      cohomologyMapAlong φ hφ (𝟙 _) n ≫
        cohomologyMapAlong (MonoidHom.id H) continuous_id (conjResMor A g h) n := by
  have hφ'eq : φ' = (innerConjHom g).comp φ := MonoidHom.ext fun x => h x
  subst hφ'eq
  have e1 : (𝟙 (Rep.res ((innerConjHom g).comp φ) A)) =
      (Rep.resFunctor φ).map (innerConjMor A g) ≫ conjResMor A g h := by
    ext a
    change a = A.ρ g⁻¹ (A.ρ g a)
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have e2 : conjResMor A g h =
      (Rep.resFunctor (MonoidHom.id H)).map (𝟙 (Rep.res φ A)) ≫ conjResMor A g h := by
    ext a
    rfl
  calc cohomologyMapAlong ((innerConjHom g).comp φ) hφ' (𝟙 _) n
      = cohomologyMapAlong ((innerConjHom g).comp φ) ((continuous_innerConjHom g).comp hφ)
          ((Rep.resFunctor φ).map (innerConjMor A g) ≫ conjResMor A g h) n := by rw [← e1]
    _ = cohomologyInnerConj A n g ≫ cohomologyMapAlong φ hφ (conjResMor A g h) n :=
        cohomologyMapAlong_comp _ _ _ _ _ _ _
    _ = cohomologyMapAlong φ hφ (conjResMor A g h) n := by
        rw [cohomologyInnerConj_eq_id, Category.id_comp]
    _ = cohomologyMapAlong (φ.comp (MonoidHom.id H)) (hφ.comp continuous_id)
          ((Rep.resFunctor (MonoidHom.id H)).map (𝟙 (Rep.res φ A)) ≫ conjResMor A g h) n := by
        rw [← e2]
        rfl
    _ = cohomologyMapAlong φ hφ (𝟙 _) n ≫
          cohomologyMapAlong (MonoidHom.id H) continuous_id (conjResMor A g h) n :=
        cohomologyMapAlong_comp _ _ _ _ _ _ _
end GroundTheory.ProfCoh
