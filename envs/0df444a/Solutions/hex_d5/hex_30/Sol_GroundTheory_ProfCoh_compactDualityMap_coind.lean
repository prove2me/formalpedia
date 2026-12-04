-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactDualityMap_coind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:04:32.155216+00:00
-- url     : https://prove2.me/submissions/86694e76-1b3c-47fa-9ce4-dabf185e4f75

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_c6.hex_cd.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_compactCupRes
import Theorems.hex_76.hex_f2.Thm_GroundTheory_ProfCoh_compactCores_mackeyCompactCohomologyIso
import Theorems.hex_40.hex_09.Thm_GroundTheory_ProfCoh_tensorHom_coindDualHom_dualEvalPairing
import Theorems.hex_ee.hex_28.Thm_GroundTheory_ProfCoh_tensorHom_zmodDualIso_zmodMulPairingRight
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_comp
import Theorems.hex_66.hex_0e.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_id
import Theorems.hex_67.hex_c5.Thm_GroundTheory_ProfCoh_compactCupRes_compactCohomologyResMap
import Theorems.hex_b8.hex_6a.Thm_GroundTheory_ProfCoh_compactDualityMap_apply
import Theorems.hex_f4.hex_2f.Thm_GroundTheory_ProfCoh_mackeyCompactCohomologyIso_compactCupRes
import Theorems.hex_05.hex_8b.Thm_GroundTheory_ProfCoh_zmodCompactDualityMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
variable {D}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hD : ∀ d : D, n • d = 0) (U : OpenSubgroup G)
    (t : compactCohomologyRes φ D 3 →+ ZMod n) {r s : ℕ} (h : r + s = 3)
    (x : cohomology (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n)) r)
    (y : compactCohomologyRes φ
      (dualRep D (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n))) s) :
    compactDualityMap φ D h t
        (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n)) x y =
      zmodCompactDualityMap φ D hD U h t ((shapiroMap U (zmodRep.{u} (U : Subgroup G) n) r).hom x)
        (coindDualCompactMap φ hD U s y) := by
  have hy : (compactCohomologyResMap φ (coindDualHom (U : Subgroup G) (ULift.{u} (ZMod n)) D) s).hom
      ((compactCohomologyResMap φ (coindDualInv (U : Subgroup G) (ULift.{u} (ZMod n)) D) s).hom y) =
        y := by
    rw [← ConcreteCategory.comp_apply, ← compactCohomologyResMap_comp,
      coindDualInv_comp_coindDualHom, compactCohomologyResMap_id]
    rfl
  rw [compactDualityMap_apply, zmodCompactDualityMap_apply]
  conv_lhs => rw [← hy]
  rw [compactCupRes_compactCohomologyResMap φ _
    ((coindDualHom (U : Subgroup G) (ULift.{u} (ZMod n)) D ⊗ₘ
      𝟙 (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n))) ≫
      dualEvalPairing D (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n)))
    _ (𝟙 _) (by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]), cohomologyMap_id,
    tensorHom_coindDualHom_dualEvalPairing, ← compactCohomologyResMap_compactCupRes,
    ← compactCores_mackeyCompactCohomologyIso, mackeyCompactCohomologyIso_compactCupRes]
  congr 2
  rw [ModuleCat.hom_id, LinearMap.id_apply]
  have e := compactCupRes_compactCohomologyResMap (mackeyFamily U φ)
    (zmodMulPairingRight n (Rep.res (U : Subgroup G).subtype D) hD)
    (dualEvalPairing (Rep.res (U : Subgroup G).subtype D) (zmodRep.{u} (U : Subgroup G) n))
    (zmodDualIso n (Rep.res (U : Subgroup G).subtype D) hD).hom (𝟙 _)
    (by rw [tensorHom_zmodDualIso_zmodMulPairingRight, MonoidalCategory.id_tensorHom_id,
      Category.id_comp]) ((Nat.add_comm s r).trans h)
    ((mackeyCompactCohomologyIso U φ
      (dualRep (Rep.res (U : Subgroup G).subtype D) (zmodRep.{u} (U : Subgroup G) n)) s).hom.hom
      ((compactCohomologyResMap φ (coindDualInv (U : Subgroup G) (ULift.{u} (ZMod n)) D) s).hom y))
    ((shapiroMap U (zmodRep.{u} (U : Subgroup G) n) r).hom x)
  rw [cohomologyMap_id, ModuleCat.hom_id, LinearMap.id_apply] at e
  exact e.symm
end GroundTheory.ProfCoh
