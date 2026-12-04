-- Prove2me | Theorems.hex_48.hex_7f.Thm_GroundTheory_ProfCoh_neg_conjHomotopyFun_coindPairing_apply
-- name    : GroundTheory.ProfCoh.neg_conjHomotopyFun_coindPairing_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:55.508025+00:00
-- url     : https://prove2.me/theorems/487fccaf-c0fe-5d8d-8e0e-bcb1c9424d7b
-- title:
--   Prof Coh: neg conj Homotopy Fun coind Pairing apply
-- statement:
--   The Prof Coh construction uses the neg conj Homotopy Fun coind Pairing apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L246-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L246-L274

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.neg_conjHomotopyFun_coindPairing_apply (ι : H →* G) (x : G) {r s m : ℕ}
    (h : r + 1 + (s + 1) = m + 1) (A : (Fin (r + 1) → G) → Rep.coind V.subtype N₁)
    (Z : (Fin (s + 1) → G) → Rep.coind V.subtype N₂) (σ : Fin m → mackeySubgroup V ι x) :
    -(conjHomotopyFun (Rep.coind V.subtype N₃) x⁻¹ m
        (fun γ => (coindPairing V μ).hom (cupCochain h A Z γ))
        (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ σ)).1 x =
      ((Rep.resFunctor (mackeyConj V ι x)).map μ).hom
          (cupCochain (G := mackeySubgroup V ι x) (A := Rep.res (mackeyConj V ι x) N₁)
            (B := Rep.res (mackeyConj V ι x) N₂) (show r + (s + 1) = m by omega)
            (fun τ => -(conjHomotopyFun (Rep.coind V.subtype N₁) x⁻¹ r A
              (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x)
            (fun τ => (Z (⇑V.subtype ∘ ⇑(mackeyConj V ι x) ∘ τ)).1 1) σ) +
        (-1 : k) ^ (r + 1) • ((Rep.resFunctor (mackeyConj V ι x)).map μ).hom
          (cupCochain (G := mackeySubgroup V ι x) (A := Rep.res (mackeyConj V ι x) N₁)
            (B := Rep.res (mackeyConj V ι x) N₂) (show r + 1 + s = m by omega)
            (fun τ => (A (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x)
            (fun τ => -(conjHomotopyFun (Rep.coind V.subtype N₂) x⁻¹ s Z
              (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x) σ) := by sorry
