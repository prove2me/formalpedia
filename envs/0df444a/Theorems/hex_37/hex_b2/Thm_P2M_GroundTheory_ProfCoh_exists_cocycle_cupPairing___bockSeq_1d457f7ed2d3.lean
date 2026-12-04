-- Prove2me | Theorems.hex_37.hex_b2.Thm_P2M_GroundTheory_ProfCoh_exists_cocycle_cupPairing___bockSeq_1d457f7ed2d3
-- name    : P2M_GroundTheory_ProfCoh_exists_cocycle_cupPairing___bockSeq_1d457f7ed2d3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:46.040247+00:00
-- url     : https://prove2.me/theorems/37b26a9a-ad5d-5c2b-a249-911861020c02
-- title:
--   P2 M Ground Theory Prof Coh exists cocycle cup Pairing   bock Seq 1d457f7ed2d3: P2 M Ground Theory Prof Coh exists cocycle cup Pairing   bock Seq 1d457f7ed2d3
-- statement:
--   The P2 M Ground Theory Prof Coh exists cocycle cup Pairing   bock Seq 1d457f7ed2d3 construction uses the P2 M Ground Theory Prof Coh exists cocycle cup Pairing   bock Seq 1d457f7ed2d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L284-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L284-L343

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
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
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)
variable {G n}

theorem P2M_GroundTheory_ProfCoh_exists_cocycle_cupPairing___bockSeq_1d457f7ed2d3 (hn : n ≠ 0) (A : Rep.{0} (ULift.{0} ℤ) G)
    [IsDiscreteRep A] (z : cocycles (zmodRep.{0} G n) 1) (a : A.ρ.invariants) :
    ∃ w : cocycles A 2, cohomologyπ A 2 w =
        cupPairing (intMulPairing G A) (show 2 + 0 = 2 from rfl)
          ((δ (bockSeq_shortExact G n hn) 1 2 rfl).hom (cohomologyπ _ 1 z)) ((H0Iso A).inv.hom a) ∧
      ∀ g h : G, cochainOf A (cocycleι A 2 w) ![g, h] = bockInt (zmodCocycleHom z) g h • (a : A) := by sorry

alias «GroundTheory».«ProfCoh».«exists_cocycle_cupPairing_δ_bockSeq» := P2M_GroundTheory_ProfCoh_exists_cocycle_cupPairing___bockSeq_1d457f7ed2d3
