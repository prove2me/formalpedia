-- Prove2me | Theorems.hex_14.hex_97.Thm_GroundTheory_ProfCoh_tateCompactCohomologyMap_comp
-- name    : GroundTheory.ProfCoh.tateCompactCohomologyMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:59.454759+00:00
-- url     : https://prove2.me/theorems/1497eba7-ac37-47ab-8c20-7fdad82294e2
-- title:
--   Prof Coh: tate Compact Cohomology Map comp
-- statement:
--   The Prof Coh construction uses the tate Compact Cohomology Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L237-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L237-L260

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Bᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Bᵥ v)]
  [∀ v, IsDiscreteRep (Cᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
  {b : ∀ v, Rep.res (φ v).toMonoidHom B ⟶ Bᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
  {Aᵣ Bᵣ Cᵣ : ∀ w, Rep.{u} k (F w)} [∀ w, IsDiscreteRep (Aᵣ w)] [∀ w, IsDiscreteRep (Bᵣ w)]
  [∀ w, IsDiscreteRep (Cᵣ w)] {ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w}
  {br : ∀ w, Rep.res (ψ w).toMonoidHom B ⟶ Bᵣ w} {cr : ∀ w, Rep.res (ψ w).toMonoidHom C ⟶ Cᵣ w}
variable (g : A ⟶ B) (gᵥ : ∀ v, Aᵥ v ⟶ Bᵥ v) (gᵣ : ∀ w, Aᵣ w ⟶ Bᵣ w)
  (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ b v)
  (hgr : ∀ w, ar w ≫ gᵣ w = (Rep.resFunctor (ψ w).toMonoidHom).map g ≫ br w)

theorem GroundTheory.ProfCoh.tateCompactCohomologyMap_comp (g' : B ⟶ C) (gᵥ' : ∀ v, Bᵥ v ⟶ Cᵥ v)
    (gᵣ' : ∀ w, Bᵣ w ⟶ Cᵣ w)
    (hg' : ∀ v, b v ≫ gᵥ' v = (Rep.resFunctor (φ v).toMonoidHom).map g' ≫ c v)
    (hgr' : ∀ w, br w ≫ gᵣ' w = (Rep.resFunctor (ψ w).toMonoidHom).map g' ≫ cr w) (n : ℕ) :
    tateCompactCohomologyMap φ ψ (g ≫ g') (fun v => gᵥ v ≫ gᵥ' v) (fun w => gᵣ w ≫ gᵣ' w)
        (fun v => by rw [reassoc_of% hg v, hg' v, Functor.map_comp, Category.assoc])
        (fun w => by rw [reassoc_of% hgr w, hgr' w, Functor.map_comp, Category.assoc]) n =
      tateCompactCohomologyMap φ ψ g gᵥ gᵣ hg hgr n ≫
        tateCompactCohomologyMap φ ψ g' gᵥ' gᵣ' hg' hgr' n := by sorry
