-- Prove2me | Theorems.hex_2f.hex_6b.Thm_UpperTheory_galE_arithFrob_eq_iota_hP
-- name    : UpperTheory.galE_arithFrob_eq_iota_hP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:26:55.81504+00:00
-- url     : https://prove2.me/theorems/2f6b1b6f-be5d-48a1-a0b7-eda999042cc5
-- title:
--   Upper Theory: gal E arith Frob eq iota h P
-- statement:
--   The Upper Theory construction uses the gal E arith Frob eq iota h P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/GalEArithFrobEqIotaHP.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/GalEArithFrobEqIotaHP.lean#L10-L27

import Mathlib
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical

theorem UpperTheory.galE_arithFrob_eq_iota_hP :
    ∀ (D : D7) (p : ℕ), p.Prime → IsResidueClassZero D p →
    ∀ (P : Ideal (𝓞 D.host.E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] (σ : D.host.E ≃ₐ[ℚ] D.host.E), IsArithFrobAt ℤ σ P →
    D.host.galE σ = (Formalism.FrobeniusOrbits.c0, D.R.iota (hP D p)) ∧ orderOf (D.host.galE σ).2 = addOrderOf (hP D p) := by sorry
