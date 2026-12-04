-- Prove2me | Theorems.hex_21.hex_42.Thm_Formalism_L2_DIV_ZscOfNum3_units
-- name    : Formalism.L2.DIV.ZscOfNum3_units
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:00.375183+00:00
-- url     : https://prove2.me/theorems/21424a00-f10e-5c13-a997-3831492081a1
-- title:
--   DIV: Zsc Of Num3 units
-- statement:
--   The DIV construction uses the Zsc Of Num3 units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumericScaleExponentEqExtended.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumericScaleExponentEqExtended.lean#L34-L41

import Mathlib
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable (A3 : FamIn3 K G Pl0 I0 Ty T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Nd : NumDatum)
  (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (Nc : ℝ)

theorem Formalism.L2.DIV.ZscOfNum3_units (Zs : DefSub A3.fam3.amb3) :
    (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).E1u = Nd.unitE Nc ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).l3u = Nd.B0 * Real.log (Real.log Nd.sc.x) ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).l6u = (Nd.R.f : ℝ) * (Nd.R.nV : ℝ) ^ 2 * Nd.Lp ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).x = Nd.sc.x ∧ (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).b = Nd.sc.b ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).la = Real.log (Fintype.card G) ∧
      (ZscOfNum3 A3 P0 ψ0 Nd eJ Nc Zs).de = 8 * (Nd.R.f : ℝ) * (Nd.R.r : ℝ) / ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ) := by sorry
