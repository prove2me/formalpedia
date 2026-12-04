-- Prove2me | Theorems.hex_23.hex_87.Thm_GroundTheory_ProfCoh_toFun_eq_torsN_zero
-- name    : GroundTheory.ProfCoh.toFun_eq_torsN_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:45.549925+00:00
-- url     : https://prove2.me/theorems/2387e4aa-8cc8-5ecb-a1df-acd1c28ff048
-- title:
--   Prof Coh: to Fun eq tors N zero
-- statement:
--   The Prof Coh construction uses the to Fun eq tors N zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L250-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L250-L269

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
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
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] [CompactSpace N] {Γ : Type*} [Group Γ] (π : G →* Γ)
  (hπ : Function.Surjective π) (hker : π.ker ≤ N)
variable {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {l : ℕ} {f : T ⟶ O} {w : f ≫ (l • 𝟙 O) = 0} (hS : (ShortComplex.mk f (l • 𝟙 O) w).ShortExact)
include hS

theorem GroundTheory.ProfCoh.toFun_eq_torsN_zero (d : AdditiveFunction.{u} l Γ)
    [Finite (TorsN (cohomology (Rep.res N.subtype O) 0) l)]
    {X : Type u} [AddCommGroup X] [Module (ZMod l) X] [Finite X] (ρX : Representation (ZMod l) Γ X)
    (e : X ≃+ cohomology (Rep.res N.subtype T) 0)
    (he : ∀ (g : G) (x : X), e (ρX (π g) x) = (cohomologyConj T N 0 g).hom (e x)) :
    d.toFun X ρX =
      (letI := conjActionOf N π hπ hker O 0;
        d.toFun (TorsN (cohomology (Rep.res N.subtype O) 0) l)
          (torsNRep Γ (cohomology (Rep.res N.subtype O) 0) l)) := by sorry
