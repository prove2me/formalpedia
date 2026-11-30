-- Prove2me | Theorems.hex_0e.hex_54.Thm_LateralTheory_EtaleFoundations_MkPf_mC_v
-- name    : LateralTheory.EtaleFoundations.MkPf.mC_v
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:42.723364+00:00
-- url     : https://prove2.me/theorems/0e54fe54-e886-50c4-aba8-3c0510d7ff11
-- title:
--   Mk Pf: m C v
-- statement:
--   The Mk Pf construction uses the m C v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsCochainMkOfCompatibleSectio.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsCochainMkOfCompatibleSectio.lean#L54-L64

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_17.hex_9d.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsCochainMkOfCompatibleSectio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MkPf
variable {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.EtaleFoundations.MkPf.mC_v (a : ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + n = s → ∀ U : Scheme.{0}, Sx E p U → Sec (I.X s) U)
    (ha : ∀ p s h (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a p s h U x) = a p s h V (x.res g))
    (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) :
    (mC a ha).v _ _ h = (chainsXIso R E p).hom ≫ mF a ha p s h := by sorry
