-- Prove2me | Theorems.hex_0b.hex_04.Thm_P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90
-- name    : P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:07.612791+00:00
-- url     : https://prove2.me/theorems/0b04d184-8e18-565b-9af2-fce891693384
-- title:
--   P2 M Ground Theory Prof Coh cup Pairing cohomology  b6b01cd09a90: P2 M Ground Theory Prof Coh cup Pairing cohomology  b6b01cd09a90
-- statement:
--   The P2 M Ground Theory Prof Coh cup Pairing cohomology  b6b01cd09a90 construction uses the P2 M Ground Theory Prof Coh cup Pairing cohomology  b6b01cd09a90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Pairing.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Pairing.lean#L46-L50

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

theorem P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90 (μ : A ⊗ B ⟶ C) (h : p + q = n) (x : _root_.GroundTheory.ProfCoh.cocycles A p)
    (y : _root_.GroundTheory.ProfCoh.cocycles B q) :
    cupPairing μ h (cohomologyπ A p x) (cohomologyπ B q y) =
      cohomologyπ C n (HomologicalComplex.cyclesMap (cochainsMap μ) n (cupCocycles h x y)) := by sorry

alias «GroundTheory».«ProfCoh».«cupPairing_cohomologyπ» := P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90
