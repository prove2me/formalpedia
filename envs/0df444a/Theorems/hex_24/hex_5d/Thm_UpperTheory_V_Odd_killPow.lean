-- Prove2me | Theorems.hex_24.hex_5d.Thm_UpperTheory_V_Odd_killPow
-- name    : UpperTheory.V.Odd.killPow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:12.856001+00:00
-- url     : https://prove2.me/theorems/245de078-3d9c-5afd-9878-7c7ad083e67e
-- title:
--   Odd: kill Pow
-- statement:
--   The Odd construction uses the kill Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/KillPow.lean#L31-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/KillPow.lean#L31-L104

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_24.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActEx
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_13.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActConj
import Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZKill
import Definitions.hex_5a.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AdjKill
import Definitions.hex_09.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DetVal
import Definitions.hex_86.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_BdxLog
import Definitions.hex_37.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_KillPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.killPow :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ), 0 < N → Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ) → ∀ (l : ℕ) [Fact l.Prime] (D : LData E Ω l), Procyc E Ω l → ∀ e : ℕ, 1 ≤ e → ∃ r : ℕ, (r : ℝ) * Real.log l ≤ C * Module.finrank ℚ E * (e + 1) * Real.log ((e : ℝ) * l * N) ∧ ∀ x ∈ ShaMinus D e, (l : ℤ_[l]) ^ r • x = 0 := by sorry
