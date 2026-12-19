-- Prove2me | solution 1 for GlobalTheory.KillsMuOrd.charPow_sub_one_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T15:48:22.746023+00:00
-- url     : https://prove2.me/submissions/64eb9c19-8890-4a90-b3af-4dc34b3b1224

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_dd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterPowPredEqOneOfKillsPrimeRoots
import Theorems.hex_cb.hex_3b.Thm_GlobalTheory_KillsMuOrd_pow_fixes
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.KillsMuOrd
namespace GlobalTheory.KillsMuOrd
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (l : ℕ) [Fact l.Prime] (C : Type) [Monoid C]
    (χ : G ℚ Ω →* C) (s : G ℚ Ω), KillsMu l χ → χ s ^ (l - 1) = 1 := by
  intro Ω _ _ l _ C _ χ s h
  rw [← map_pow]
  exact h _ fun ζ hζ => pow_fixes l s ζ hζ
end GlobalTheory.KillsMuOrd
