-- Prove2me | Theorems.hex_1c.hex_d2.Thm_GroundTheory_ProfCoh_braiding_comp_zmodMulPairingRight
-- name    : GroundTheory.ProfCoh.braiding_comp_zmodMulPairingRight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:43.168485+00:00
-- url     : https://prove2.me/theorems/1cd2c2f1-5151-5685-befd-4bafa849cc46
-- title:
--   Prof Coh: braiding comp zmod Mul Pairing Right
-- statement:
--   The Prof Coh construction uses the braiding comp zmod Mul Pairing Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseSwap.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseSwap.lean#L24-L26

import Mathlib
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Definitions.hex_82.hex_75.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseSwap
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D] (hD : ∀ d : D, n • d = 0)
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep D]

theorem GroundTheory.ProfCoh.braiding_comp_zmodMulPairingRight :
    (β_ (zmodRep.{u} G n) D).hom ≫ zmodMulPairingRight n D hD = zmodMulPairing n D hD := by sorry
