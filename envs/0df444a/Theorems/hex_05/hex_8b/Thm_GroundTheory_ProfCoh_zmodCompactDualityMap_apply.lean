-- Prove2me | Theorems.hex_05.hex_8b.Thm_GroundTheory_ProfCoh_zmodCompactDualityMap_apply
-- name    : GroundTheory.ProfCoh.zmodCompactDualityMap_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:56:16.463863+00:00
-- url     : https://prove2.me/theorems/058b0a22-0807-5276-b44d-b72e5f0fd659
-- title:
--   Prof Coh: zmod Compact Duality Map apply
-- statement:
--   The Prof Coh construction uses the zmod Compact Duality Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/IsDiscreteRepResHomCoindRes.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/IsDiscreteRepResHomCoindRes.lean#L124-L132

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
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
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)

theorem GroundTheory.ProfCoh.zmodCompactDualityMap_apply (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D] {n : ℕ}
    (hD : ∀ d : D, n • d = 0) (U : OpenSubgroup G) {m r s : ℕ} (h : r + s = m)
    (t : compactCohomologyRes φ D m →+ ZMod n) (x : cohomology (zmodRep.{u} (U : Subgroup G) n) r)
    (y : compactCohomologyRes (mackeyFamily U φ) (Rep.res (U : Subgroup G).subtype D) s) :
    zmodCompactDualityMap φ D hD U h t x y =
      t ((compactCores φ U D m).hom (compactCupRes (mackeyFamily U φ)
        (zmodMulPairingRight n (Rep.res (U : Subgroup G).subtype D) hD)
        ((Nat.add_comm s r).trans h) y x)) := by sorry
