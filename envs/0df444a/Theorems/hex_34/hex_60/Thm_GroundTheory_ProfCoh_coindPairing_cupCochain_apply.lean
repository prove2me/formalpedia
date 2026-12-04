-- Prove2me | Theorems.hex_34.hex_60.Thm_GroundTheory_ProfCoh_coindPairing_cupCochain_apply
-- name    : GroundTheory.ProfCoh.coindPairing_cupCochain_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:38:05.900144+00:00
-- url     : https://prove2.me/theorems/34608a45-b826-53ad-bf10-7f73cc26bbfd
-- title:
--   Prof Coh: coind Pairing cup Cochain apply
-- statement:
--   The Prof Coh construction uses the coind Pairing cup Cochain apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L86-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L86-L107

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H] (V : Subgroup G)
  {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.coindPairing_cupCochain_apply (ι : H →* G) (x : G) {r s n : ℕ} (h : r + s = n)
    (F : (Fin r → H) → Rep.coind V.subtype N₁) (E : (Fin s → H) → Rep.coind V.subtype N₂)
    (σ : Fin n → mackeySubgroup V ι x) :
    (((Rep.resFunctor ι).map (coindPairing V μ)).hom
        (cupCochain (G := H) (A := Rep.res ι (Rep.coind V.subtype N₁))
          (B := Rep.res ι (Rep.coind V.subtype N₂)) h F E
          (⇑(mackeySubgroup V ι x).subtype ∘ σ))).1 x =
      ((Rep.resFunctor (mackeyConj V ι x)).map μ).hom
        (cupCochain (G := mackeySubgroup V ι x) (A := Rep.res (mackeyConj V ι x) N₁)
          (B := Rep.res (mackeyConj V ι x) N₂) h
          (fun τ : Fin r → mackeySubgroup V ι x => (F (⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x)
          (fun τ : Fin s → mackeySubgroup V ι x => (E (⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x)
          σ) := by sorry
