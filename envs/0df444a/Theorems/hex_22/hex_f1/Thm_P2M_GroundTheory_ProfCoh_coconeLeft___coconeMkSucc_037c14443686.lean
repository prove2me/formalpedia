-- Prove2me | Theorems.hex_22.hex_f1.Thm_P2M_GroundTheory_ProfCoh_coconeLeft___coconeMkSucc_037c14443686
-- name    : P2M_GroundTheory_ProfCoh_coconeLeft___coconeMkSucc_037c14443686
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T00:44:50.207225+00:00
-- url     : https://prove2.me/theorems/22f12a30-9dc2-5835-8442-3488bb4e4613
-- title:
--   P2 M Ground Theory Prof Coh cocone Left   cocone Mk Succ 037c14443686: P2 M Ground Theory Prof Coh cocone Left   cocone Mk Succ 037c14443686
-- statement:
--   The P2 M Ground Theory Prof Coh cocone Left   cocone Mk Succ 037c14443686 construction uses the P2 M Ground Theory Prof Coh cocone Left   cocone Mk Succ 037c14443686 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L450-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L450-L457

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k] {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)

theorem P2M_GroundTheory_ProfCoh_coconeLeft___coconeMkSucc_037c14443686 {K' L' N N' : CochainComplex (ModuleCat.{u} k) ℕ} {f' : K' ⟶ L'}
    (μL : LeibnizPairing L N' L') (ρ : N ⟶ N') (μK : LeibnizPairing K N K')
    (hc : ∀ {r s n : ℕ} (h : r + s = n) (x : K.X r) (z : N.X s),
      (f'.f n).hom (μK.μ h x z) = μL.μ h ((f.f r).hom x) ((ρ.f s).hom z))
    {r s m : ℕ} (h : r + 1 + s = m + 1) (h0 : r + s = m) (x : K.X (r + 1)) (y : L.X r) (z : N.X s) :
    (LeibnizPairing.coconeLeft μL ρ μK hc).μ h (coconeMkSucc f x y) z =
      coconeMkSucc f' (μK.μ h x z) (μL.μ h0 y ((ρ.f s).hom z)) := by sorry

alias «GroundTheory».«ProfCoh».«coconeLeft_μ_coconeMkSucc» := P2M_GroundTheory_ProfCoh_coconeLeft___coconeMkSucc_037c14443686
