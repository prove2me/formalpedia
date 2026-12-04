-- Prove2me | Theorems.hex_13.hex_b6.Thm_GroundTheory_ProfCoh_LeibnizPairing_homology_homologyMap
-- name    : GroundTheory.ProfCoh.LeibnizPairing.homology_homologyMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:08:15.816277+00:00
-- url     : https://prove2.me/theorems/13b6a052-7a66-5bcd-ad4d-62fc68de5f3d
-- title:
--   Leibniz Pairing: homology homology Map
-- statement:
--   The Leibniz Pairing construction uses the homology homology Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Natural.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Natural.lean#L20-L36

import Mathlib
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k : Type u} [CommRing k] {M M' N N' P : CochainComplex (ModuleCat.{u} k) ℕ}

theorem GroundTheory.ProfCoh.LeibnizPairing.homology_homologyMap (μ₁ : LeibnizPairing M N P)
    (μ₂ : LeibnizPairing M' N' P) (f : M ⟶ M') (g : N' ⟶ N)
    (hfg : ∀ {r s n : ℕ} (h : r + s = n) (x : M.X r) (y : N'.X s),
      μ₁.μ h x ((g.f s).hom y) = μ₂.μ h ((f.f r).hom x) y)
    {r s n : ℕ} (h : r + s = n) (x : M.homology r) (y : N'.homology s) :
    μ₁.homology h x ((HomologicalComplex.homologyMap g s).hom y) =
      μ₂.homology h ((HomologicalComplex.homologyMap f r).hom x) y := by sorry
