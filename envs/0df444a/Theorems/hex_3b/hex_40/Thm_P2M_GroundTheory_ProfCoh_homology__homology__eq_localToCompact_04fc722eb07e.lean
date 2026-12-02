-- Prove2me | Theorems.hex_3b.hex_40.Thm_P2M_GroundTheory_ProfCoh_homology__homology__eq_localToCompact_04fc722eb07e
-- name    : P2M_GroundTheory_ProfCoh_homology__homology__eq_localToCompact_04fc722eb07e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:13:38.028143+00:00
-- url     : https://prove2.me/theorems/3b4018b2-bfaf-573b-b28a-3d3f6842c8e0
-- title:
--   P2 M Ground Theory Prof Coh homology  homology  eq local To Compact 04fc722eb07e: P2 M Ground Theory Prof Coh homology  homology  eq local To Compact 04fc722eb07e
-- statement:
--   The P2 M Ground Theory Prof Coh homology  homology  eq local To Compact 04fc722eb07e construction uses the P2 M Ground Theory Prof Coh homology  homology  eq local To Compact 04fc722eb07e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupCone.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupCone.lean#L96-L108

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_55.hex_3b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupCone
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
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
omit [IsDiscreteRep A] [IsDiscreteRep B] [∀ v, IsDiscreteRep (Aᵥ v)]

theorem P2M_GroundTheory_ProfCoh_homology__homology__eq_localToCompact_04fc722eb07e {m : ℕ}
    (w : (piComplex fun v => cochainsComplex (Cᵥ v)).cycles m) :
    (mappingCoconeNat.homologyδ (localRes φ C Cᵥ c) m).hom
        (((piComplex fun v => cochainsComplex (Cᵥ v)).homologyπ m).hom w) =
      (localToCompact φ C Cᵥ c m).hom (fun v => ((cochainsComplex (Cᵥ v)).homologyπ m).hom
        ((HomologicalComplex.cyclesMap (piProj (fun v => cochainsComplex (Cᵥ v)) v) m).hom w)) := by sorry

alias «GroundTheory».«ProfCoh».«homologyδ_homologyπ_eq_localToCompact» := P2M_GroundTheory_ProfCoh_homology__homology__eq_localToCompact_04fc722eb07e
