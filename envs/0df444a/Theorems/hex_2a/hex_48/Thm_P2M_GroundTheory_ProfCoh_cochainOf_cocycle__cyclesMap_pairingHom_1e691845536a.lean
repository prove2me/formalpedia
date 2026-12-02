-- Prove2me | Theorems.hex_2a.hex_48.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_pairingHom_1e691845536a
-- name    : P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_pairingHom_1e691845536a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:09.115064+00:00
-- url     : https://prove2.me/theorems/2a48b601-37fe-54f7-b54c-d4242e505276
-- title:
--   P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map pairing Hom 1e691845536a: P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map pairing Hom 1e691845536a
-- statement:
--   The P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map pairing Hom 1e691845536a construction uses the P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map pairing Hom 1e691845536a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Pairing.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Pairing.lean#L62-L70

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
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
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C] {p q n : ℕ}

theorem P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_pairingHom_1e691845536a (β : A →ₗ[k] B →ₗ[k] C)
    (hβ : ∀ (g : G) (a : A) (b : B), β (A.ρ g a) (B.ρ g b) = C.ρ g (β a b)) (h : p + q = n)
    (x : _root_.GroundTheory.ProfCoh.cocycles A p) (y : _root_.GroundTheory.ProfCoh.cocycles B q) (s : Fin n → G) :
    cochainOf C (cocycleι C n
        (HomologicalComplex.cyclesMap (cochainsMap (pairingHom β hβ)) n (cupCocycles h x y))) s =
      β (cochainOf A (cocycleι A p x) (fun i : Fin p => s ⟨i, by omega⟩))
        (B.ρ (Fin.partialProd s ⟨p, by omega⟩)
          (cochainOf B (cocycleι B q y) fun j : Fin q => s ⟨p + j, by omega⟩)) := by sorry

alias «GroundTheory».«ProfCoh».«cochainOf_cocycleι_cyclesMap_pairingHom» := P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_pairingHom_1e691845536a
