-- Prove2me | Theorems.hex_26.hex_48.Thm_UpperTheory_V_Odd_resKill
-- name    : UpperTheory.V.Odd.resKill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:49.521872+00:00
-- url     : https://prove2.me/theorems/2648b506-748e-5d77-8ba2-0c9326280630
-- title:
--   Odd: res Kill
-- statement:
--   The Odd construction uses the res Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ResKill.lean#L14-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ResKill.lean#L14-L115

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_84.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfMem
import Definitions.hex_20.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfConj
import Definitions.hex_cb.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_XdualExt
import Definitions.hex_a8.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_RestrMem
import Definitions.hex_a2.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LiftEx
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_aa.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_HomKill
import Definitions.hex_e0.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_FixLev
import Definitions.hex_c4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ContinuousToTorsionBounded
import Definitions.hex_86.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ResKill
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.resKill :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℕ) (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)), IsCycAct Ω N ρ → ∀ a : ℕ, Odd a → a.Coprime (N * l) → ∀ x ∈ Sha D (e : ℤ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (M : ℕ) [NeZero M] (h : N ∣ M), M = N * l ^ m → ∀ u : Uinf E Ω l, u.1 ∈ fixMu E Ω N → resInf D (e : ℤ) ((actRep D (e : ℤ) ρ).asAlgebraHom (coefMap ℤ_[l] (Gq ρ) (ytEl e a ((piQ ρ)⁻¹.comp (ZMod.unitsMap h)))) x) u = 0 := by sorry
