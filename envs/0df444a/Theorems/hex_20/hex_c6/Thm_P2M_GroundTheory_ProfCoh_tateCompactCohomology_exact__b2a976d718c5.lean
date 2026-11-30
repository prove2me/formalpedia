-- Prove2me | Theorems.hex_20.hex_c6.Thm_P2M_GroundTheory_ProfCoh_tateCompactCohomology_exact__b2a976d718c5
-- name    : P2M_GroundTheory_ProfCoh_tateCompactCohomology_exact__b2a976d718c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:52.593633+00:00
-- url     : https://prove2.me/theorems/20c6cb81-a075-5546-b561-5e47c4439148
-- title:
--   P2 M Ground Theory Prof Coh tate Compact Cohomology exact  b2a976d718c5: P2 M Ground Theory Prof Coh tate Compact Cohomology exact  b2a976d718c5
-- statement:
--   The P2 M Ground Theory Prof Coh tate Compact Cohomology exact  b2a976d718c5 construction uses the P2 M Ground Theory Prof Coh tate Compact Cohomology exact  b2a976d718c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L457-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L457-L465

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
variable (S : ShortComplex (Rep.{u} k G)) [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (Sᵥ : ∀ v, ShortComplex (Rep.{u} k (H v))) [∀ v, IsDiscreteRep (Sᵥ v).X₁]
  [∀ v, IsDiscreteRep (Sᵥ v).X₂] [∀ v, IsDiscreteRep (Sᵥ v).X₃]
  (s : ∀ v, S.map (Rep.resFunctor (φ v).toMonoidHom) ⟶ Sᵥ v)
  (Sᵣ : ∀ w, ShortComplex (Rep.{u} k (F w))) [∀ w, IsDiscreteRep (Sᵣ w).X₁]
  [∀ w, IsDiscreteRep (Sᵣ w).X₂] [∀ w, IsDiscreteRep (Sᵣ w).X₃]
  (sr : ∀ w, S.map (Rep.resFunctor (ψ w).toMonoidHom) ⟶ Sᵣ w)
variable {S Sᵥ Sᵣ}
variable (hS : S.ShortExact) (hSᵥ : ∀ v, (Sᵥ v).ShortExact) (hSᵣ : ∀ w, (Sᵣ w).ShortExact)
include hS hSᵥ hSᵣ

theorem P2M_GroundTheory_ProfCoh_tateCompactCohomology_exact__b2a976d718c5 (n : ℕ) :
    (ShortComplex.mk _ _ (tateCompactCohomologyMap_f_g φ ψ S Sᵥ s Sᵣ sr n)).Exact := by sorry

alias «GroundTheory».«ProfCoh».«tateCompactCohomology_exact₂» := P2M_GroundTheory_ProfCoh_tateCompactCohomology_exact__b2a976d718c5
