-- Prove2me | Theorems.hex_1b.hex_53.Thm_GlobalTheory_SphGal_hasSatGL_twist
-- name    : GlobalTheory.SphGal.hasSatGL_twist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:47:58.992414+00:00
-- url     : https://prove2.me/theorems/1b534eb1-eed2-58f1-adac-abaa5bd7366a
-- title:
--   Sph Gal: has Sat GL twist
-- statement:
--   The Sph Gal construction uses the has Sat GL twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SatakeParametersOfTwist.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SatakeParametersOfTwist.lean#L80-L86

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.SphGal
open GlobalTheory.LFun GlobalTheory.PRep
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {m : ℕ}

theorem GlobalTheory.SphGal.hasSatGL_twist (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m : ℕ) (π : CuspSub E m)
    (χ : Formalism.L2.Host.HChar E) (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ) (hχ : χ.UnrAt w)
    (h : GlobalTheory.LFun.HasSatGL w (π.locRep w) B) :
    GlobalTheory.LFun.HasSatGL w ((π.twist χ).locRep w) (B.map (· * χ.val w)) := by sorry
