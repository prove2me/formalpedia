-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_compactCup_homology__eq_homology__ac9309473901
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:17:53.016826+00:00
-- url     : https://prove2.me/submissions/7876aa75-6197-490e-868d-35034cc9a26e

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_55.hex_3b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupCone
import Theorems.hex_ed.hex_1e.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_eq_homology__d52173c07f7c
import Theorems.hex_13.hex_b3.Thm_GroundTheory_ProfCoh_localRes_cupPairingCochains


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
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (μᵥ : ∀ v, Aᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
    (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
      resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ μᵥ v)
    {p s m : ℕ} (h : p + 1 + s = m + 1) (X : (compactCochains φ A Aᵥ a).cycles (p + 1))
    (e : (cochainsComplex B).cycles s) (q : (cochainsComplex C).X m)
    (w : (piComplex fun v => cochainsComplex (Cᵥ v)).cycles m)
    (hq : ((cochainsComplex C).d m (m + 1)).hom q = cupPairingCochains μ h
      (((compactCochains φ A Aᵥ a).iCycles (p + 1)).hom X).1 (((cochainsComplex B).iCycles s).hom e))
    (hw : ((piComplex fun v => cochainsComplex (Cᵥ v)).iCycles m).hom w =
      (LeibnizPairing.pi fun v => cupLeibniz (μᵥ v)).μ (show p + s = m by omega)
        (show (piComplex fun v => cochainsComplex (Aᵥ v)).X p from
          (((compactCochains φ A Aᵥ a).iCycles (p + 1)).hom X).2)
        (((localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) fun _ => 𝟙 _).f s).hom
          (((cochainsComplex B).iCycles s).hom e)) -
      ((localRes φ C Cᵥ c).f m).hom q) :
    compactCup φ μ μᵥ hμ h (((compactCochains φ A Aᵥ a).homologyπ (p + 1)).hom X)
        (((cochainsComplex B).homologyπ s).hom e) =
      (mappingCoconeNat.homologyδ (localRes φ C Cᵥ c) m).hom
        (((piComplex fun v => cochainsComplex (Cᵥ v)).homologyπ m).hom w) :=
  LeibnizPairing.coconeLeft_homology_eq_homologyδ _ _ _ (localRes_cupPairingCochains φ μ μᵥ hμ) h X e q w hq hw
end GroundTheory.ProfCoh
