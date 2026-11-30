-- Prove2me | solution 1 for UpperTheory.V.Pa.pl_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:29.763367+00:00
-- url     : https://prove2.me/submissions/b6047f96-dded-443e-98c1-2b2aeb733ff2

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Definitions.hex_02.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ResMap
import Definitions.hex_20.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlMap
import Theorems.hex_20.hex_ab.Thm_UpperTheory_V_AlgebraTools_proLRes_map
import Theorems.hex_cc.hex_35.Thm_UpperTheory_V_Pa_pl_props


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (Γ Γ' : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [TotallyDisconnectedSpace Γ'] (f : Γ →* Γ') (H : Subgroup Γ') [H.Normal], IsOpen (H : Set Γ') → Continuous f → Function.Surjective f → (PL l (H.comap f)).map f = PL l H := by
  intro l _ Γ Γ' _ _ _ _ _ _ _ _ _ _ f H _ hH hf hsurj
  have hH' : IsOpen ((H.comap f : Subgroup Γ) : Set Γ) := hH.preimage hf
  haveI : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hH).isCompact
  haveI : CompactSpace (H.comap f) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hH').isCompact
  let g : (H.comap f) →* H := f.subgroupComap H
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgs : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hcomp : f.comp (H.comap f).subtype = H.subtype.comp g := by
    ext x
    rfl
  rw [(pl_props l Γ (H.comap f) hH').2.2.2.2.2, (pl_props l Γ' H hH).2.2.2.2.2]
  unfold proLResOf
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, proLRes_map l _ _ g hg hgs]
end UpperTheory.V.Pa
