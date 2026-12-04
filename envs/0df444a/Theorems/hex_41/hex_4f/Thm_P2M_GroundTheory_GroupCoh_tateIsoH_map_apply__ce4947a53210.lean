-- Prove2me | Theorems.hex_41.hex_4f.Thm_P2M_GroundTheory_GroupCoh_tateIsoH_map_apply__ce4947a53210
-- name    : P2M_GroundTheory_GroupCoh_tateIsoH_map_apply__ce4947a53210
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:30.339138+00:00
-- url     : https://prove2.me/theorems/414f89b1-5dc4-5217-aac7-a8bd7baf087c
-- title:
--   P2 M Ground Theory Group Coh tate Iso H map apply  ce4947a53210: P2 M Ground Theory Group Coh tate Iso H map apply  ce4947a53210
-- statement:
--   The P2 M Ground Theory Group Coh tate Iso H map apply  ce4947a53210 construction uses the P2 M Ground Theory Group Coh tate Iso H map apply  ce4947a53210 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/HighFinite.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/HighFinite.lean#L59-L64

import Mathlib
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
import Definitions.hex_26.hex_07.Def_GroundTheory_TateCohomology_CupTateNatural
import Definitions.hex_7e.hex_4e.Def_GroundTheory_TateCohomology_CupFunctorial
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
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
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory MonoidalCategory groupCohomology Rep
variable {Γ : Type} [Group Γ] [Fintype Γ] (M : Rep ℤ Γ) (u : groupCohomology M 2)
  (h1 : ∀ S : Subgroup Γ, Limits.IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup Γ,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup Γ) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
omit [Fintype Γ]

theorem P2M_GroundTheory_GroupCoh_tateIsoH_map_apply__ce4947a53210 {X Y : Rep ℤ Γ} [Fintype Γ] (φ : X ⟶ Y) {p : ℤ} (n : ℕ) [NeZero n]
    (hp : p = n) (x : tateCohomology X p) :
    (tateIsoH Y p n hp).hom.hom (((tateCohomologyFunctor p).map φ).hom x) =
      groupCohomology.map (MonoidHom.id Γ) φ n ((tateIsoH X p n hp).hom.hom x) := by sorry

alias «GroundTheory».«GroupCoh».«tateIsoH_map_apply'» := P2M_GroundTheory_GroupCoh_tateIsoH_map_apply__ce4947a53210
