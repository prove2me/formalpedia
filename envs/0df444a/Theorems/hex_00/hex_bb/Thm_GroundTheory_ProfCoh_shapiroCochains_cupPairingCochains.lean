-- Prove2me | Theorems.hex_00.hex_bb.Thm_GroundTheory_ProfCoh_shapiroCochains_cupPairingCochains
-- name    : GroundTheory.ProfCoh.shapiroCochains_cupPairingCochains
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:29.519485+00:00
-- url     : https://prove2.me/theorems/00bb1abe-ba9f-5c6f-a043-7e7bd4d1dc4d
-- title:
--   Prof Coh: shapiro Cochains cup Pairing Cochains
-- statement:
--   The Prof Coh construction uses the shapiro Cochains cup Pairing Cochains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L60-L77

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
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
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (V : OpenSubgroup G) {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁]
  [IsDiscreteRep N₂] [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.shapiroCochains_cupPairingCochains {r s n : ℕ} (h : r + s = n)
    (x : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₁)).X r)
    (z : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₂)).X s) :
    ((shapiroCochains V N₃).f n).hom (cupPairingCochains (coindPairing (V : Subgroup G) μ) h x z) =
      cupPairingCochains μ h (((shapiroCochains V N₁).f r).hom x)
        (((shapiroCochains V N₂).f s).hom z) := by sorry
