-- Prove2me | Theorems.hex_40.hex_d7.Thm_UpperTheory_V_GradeZeroInterpolatingElement_m4
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.m4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:35.536615+00:00
-- url     : https://prove2.me/theorems/40d778be-5ccc-5eb0-8a13-031da657e8ef
-- title:
--   Grade Zero Interpolating Element: m4
-- statement:
--   The Grade Zero Interpolating Element construction uses the m4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsLiftOfDerivationOnIdeal.lean#L234-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsLiftOfDerivationOnIdeal.lean#L234-L250

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_b7.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TwoIrr
import Definitions.hex_ad.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtLift
import Definitions.hex_5d.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtScale
import Definitions.hex_64.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtActInternal
import Definitions.hex_1a.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtExt
import Definitions.hex_a1.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanScale
import Definitions.hex_36.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_RigidDiag
import Definitions.hex_f7.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_WcompMulHomog
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SInternal
import Definitions.hex_66.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EptInt
import Definitions.hex_c6.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsLiftOfDerivationOnIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.m4 :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, ∀ [GradedAlgebra M.gr], Loc.LocalPublishedTheorems → SoV Ω l → D.Fin0 → D.NoEnd → D.AllIrr D.RigidAt → Alg.M4 M.gr (PadicAlgCl l) M.eqns.ideal := by sorry
