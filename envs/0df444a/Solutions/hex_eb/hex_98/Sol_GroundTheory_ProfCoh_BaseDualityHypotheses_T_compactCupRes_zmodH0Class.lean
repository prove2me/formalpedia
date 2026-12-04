-- Prove2me | solution 1 for GroundTheory.ProfCoh.BaseDualityHypotheses.T_compactCupRes_zmodH0Class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:02.103142+00:00
-- url     : https://prove2.me/submissions/7903ec4a-784c-4ee2-9bf5-3dcb9ecb1484

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_a2.hex_5f.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_h0Class
import Theorems.hex_80.hex_51.Thm_GroundTheory_ProfCoh_cupPairing_h0Class
import Theorems.hex_41.hex_36.Thm_GroundTheory_ProfCoh_pairWith_pairingRes_zmodMulPairingRight
import Theorems.hex_59.hex_cc.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_localToCompact_two_surjective
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_b5.hex_e9.Thm_GroundTheory_ProfCoh_compactCup_localToCompact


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
  [TotallyDisconnectedSpace G]
  {ι : Type u} [Fintype ι] [Nonempty ι] {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] [∀ v, CompactSpace (H v)] [∀ v, TotallyDisconnectedSpace (H v)]
  {φ : ∀ v, H v →ₜ* G} {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {hD : ∀ d : D, n • d = 0} {t : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ ZMod n}
  {T : compactCohomologyRes φ D 3 →+ ZMod n}
open GroundTheory.ProfCoh.BaseDualityHypotheses
variable (hyp : BaseDualityHypotheses φ D hD t T)
include hyp
omit [CompactSpace G] [TotallyDisconnectedSpace G] [∀ v, CompactSpace (H v)]
  [∀ v, TotallyDisconnectedSpace (H v)] [Nonempty ι]
namespace GroundTheory.ProfCoh.BaseDualityHypotheses
theorem _root_.solution (h : 3 + 0 = 3) (a : ZMod n) (y : compactCohomologyRes φ D 3) :
    T (compactCupRes φ (zmodMulPairingRight n D hD) h y (zmodH0Class a)) = a.val • T y := by
  obtain ⟨ξ, rfl⟩ := hyp.localToCompact_two_surjective y
  have e := compactCup_localToCompact φ (zmodMulPairingRight n D hD)
    (fun v => pairingRes (φ v).toMonoidHom (zmodMulPairingRight n D hD))
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom (zmodMulPairingRight n D hD))
    (show 2 + 0 = 2 from rfl) h ξ (zmodH0Class a)
  have hloc : ∀ v, cupPairing (pairingRes (φ v).toMonoidHom (zmodMulPairingRight n D hD)) (show 2 + 0 = 2 from rfl)
      (ξ v) ((cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) 0).hom
        (zmodH0Class a)) = a.val • ξ v := fun v => by
    rw [show zmodH0Class a = h0Class (zmodRep.{u} G n) (ULift.up a) (fun g => zmodRep_ρ_apply g _) from rfl,
      cohomologyMapAlong_h0Class, cupPairing_h0Class, pairWith_pairingRes_zmodMulPairingRight,
      cohomologyMap_nsmul_id_apply]
  refine (congrArg T e).trans ?_
  rw [show (fun v => cupPairing (pairingRes (φ v).toMonoidHom (zmodMulPairingRight n D hD))
      (show 2 + 0 = 2 from rfl) (ξ v) ((cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v))
        (𝟙 _) 0).hom (zmodH0Class a))) = a.val • ξ from funext fun v => hloc v, map_nsmul, map_nsmul]
end GroundTheory.ProfCoh.BaseDualityHypotheses
