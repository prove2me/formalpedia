-- Prove2me | Theorems.hex_01.hex_0a.Thm_KStar_TotallyRealRoots_aut_comp_embedding
-- name    : KStar.TotallyRealRoots.aut_comp_embedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:47.85675+00:00
-- url     : https://prove2.me/theorems/010a43fe-74b2-4dfa-8de9-becf0939faf7
-- title:
--   Totally Real Roots: aut comp embedding
-- statement:
--   The Totally Real Roots construction uses the aut comp embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAut.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAut.lean#L27-L43

import Definitions.hex_c5.hex_e4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDefs
import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots

theorem KStar.TotallyRealRoots.aut_comp_embedding {Ω : Type*} [Field Ω] [CharZero Ω] {N : ℕ} [NeZero N] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {N} ℚ K] (φ : K →+* Ω) (g : Ω →+* Ω) (a : (ZMod N)ˣ)
    (h : ∀ ζ : Ω, ζ ^ N = 1 → g ζ = ζ ^ (a : ZMod N).val) (x : K) :
    g (φ x) = φ ((IsCyclotomicExtension.Rat.galEquivZMod N K).symm a x) := by sorry
