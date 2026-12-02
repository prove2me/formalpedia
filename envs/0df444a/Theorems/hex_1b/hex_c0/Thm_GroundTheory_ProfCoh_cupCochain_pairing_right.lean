-- Prove2me | Theorems.hex_1b.hex_c0.Thm_GroundTheory_ProfCoh_cupCochain_pairing_right
-- name    : GroundTheory.ProfCoh.cupCochain_pairing_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:53.10778+00:00
-- url     : https://prove2.me/theorems/1bc0d431-2d79-5666-bf29-4bca1d2a5427
-- title:
--   Prof Coh: cup Cochain pairing right
-- statement:
--   The Prof Coh construction uses the cup Cochain pairing right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/DeltaPairing.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/DeltaPairing.lean#L35-L43

import Mathlib
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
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
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S T : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [IsDiscreteRep T.X₁] [IsDiscreteRep T.X₂] [IsDiscreteRep T.X₃]
  {C : Rep.{u} k G} [IsDiscreteRep C]
  (μ₁ : S.X₁ ⊗ T.X₃ ⟶ C) (μ₂ : S.X₂ ⊗ T.X₂ ⟶ C) (μ₃ : S.X₃ ⊗ T.X₁ ⟶ C)
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] [IsDiscreteRep T.X₁]
  [IsDiscreteRep T.X₂] [IsDiscreteRep T.X₃] [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.cupCochain_pairing_right (h₂₃ : (𝟙 S.X₂ ⊗ₘ T.f) ≫ μ₂ = (S.g ⊗ₘ 𝟙 T.X₁) ≫ μ₃)
    {p q n : ℕ} (h : p + q = n) (a : (Fin p → G) → S.X₂) (b : (Fin q → G) → T.X₁)
    (σ : Fin n → G) :
    μ₂.hom (cupCochain h a (fun τ => T.f.hom (b τ)) σ) =
      μ₃.hom (cupCochain h (fun τ => S.g.hom (a τ)) b σ) := by sorry
