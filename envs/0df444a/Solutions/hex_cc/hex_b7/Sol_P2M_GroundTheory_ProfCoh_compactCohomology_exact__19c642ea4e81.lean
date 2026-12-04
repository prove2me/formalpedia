-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_compactCohomology_exact__19c642ea4e81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:54:30.558823+00:00
-- url     : https://prove2.me/submissions/a46d20f4-f03e-4e11-871c-e1cb17582da5

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Theorems.hex_ab.hex_fe.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4a4c0e3502eb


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
variable (S : ShortComplex (Rep.{u} k G)) [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (Sᵥ : ∀ v, ShortComplex (Rep.{u} k (H v))) [∀ v, IsDiscreteRep (Sᵥ v).X₁]
  [∀ v, IsDiscreteRep (Sᵥ v).X₂] [∀ v, IsDiscreteRep (Sᵥ v).X₃]
  (s : ∀ v, S.map (Rep.resFunctor (φ v).toMonoidHom) ⟶ Sᵥ v)
variable {S Sᵥ}
variable (hS : S.ShortExact) (hSᵥ : ∀ v, (Sᵥ v).ShortExact)
namespace GroundTheory.ProfCoh
private theorem p2mGenuineProof (n : ℕ) :
    (ShortComplex.mk (compactCohomologyMap φ S.g (fun v => (Sᵥ v).g) (fun v => (s v).comm₂₃) n)
      (compactδ φ s hS hSᵥ n)
      ((compactCochains_shortExact φ s hS hSᵥ).comp_δ n (n + 1) rfl)).Exact :=
  (compactCochains_shortExact φ s hS hSᵥ).homology_exact₃ n (n + 1) rfl
private abbrev p2mPackedProofType : Prop := (fun {P : Prop} (_ : P) => P) (@p2mGenuineProof.{u})

theorem _root_.solution : p2mPackedProofType.{u} := @p2mGenuineProof.{u}

end GroundTheory.ProfCoh
