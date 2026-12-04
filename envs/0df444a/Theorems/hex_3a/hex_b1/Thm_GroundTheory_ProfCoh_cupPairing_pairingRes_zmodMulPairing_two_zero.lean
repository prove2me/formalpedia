-- Prove2me | Theorems.hex_3a.hex_b1.Thm_GroundTheory_ProfCoh_cupPairing_pairingRes_zmodMulPairing_two_zero
-- name    : GroundTheory.ProfCoh.cupPairing_pairingRes_zmodMulPairing_two_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:25.177628+00:00
-- url     : https://prove2.me/theorems/3ab11407-76e8-51c8-a4b4-8869f118c531
-- title:
--   Prof Coh: cup Pairing pairing Res zmod Mul Pairing two zero
-- statement:
--   The Prof Coh construction uses the cup Pairing pairing Res zmod Mul Pairing two zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L221-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L221-L227

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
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
variable {G K : Type u} [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TotallyDisconnectedSpace K] (ψ : K →* G) {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep (Rep.res ψ D)] [IsDiscreteRep (Rep.res ψ (zmodRep.{u} G n))] (hD : ∀ d : D, n • d = 0)

theorem GroundTheory.ProfCoh.cupPairing_pairingRes_zmodMulPairing_two_zero (h : 2 + 0 = 2) (h' : 0 + 2 = 2)
    (ξ : cohomology (Rep.res ψ (zmodRep.{u} G n)) 2) (η : cohomology (Rep.res ψ D) 0) :
    cupPairing (pairingRes ψ (zmodMulPairing n D hD)) h ξ η =
      cupPairing (pairingRes ψ (zmodMulPairingRight n D hD)) h' η ξ := by sorry
