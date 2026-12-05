-- Prove2me | Theorems.hex_00.hex_f3.Thm_UpperTheory_V_U3_Dat_rhoK_apply
-- name    : UpperTheory.V.U3.Dat.rhoK_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:23.567479+00:00
-- url     : https://prove2.me/theorems/00f38811-ccc5-58c8-883b-5c3def26e702
-- title:
--   Dat: rho K apply
-- statement:
--   The Dat construction uses the rho K apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/RhoKApply.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/RhoKApply.lean#L73-L74

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_f0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Counts
import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_RhoKApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg
open IsLocalRing Matrix Formalism.MainNotions.N GlobalTheory.GalOfCusp
open UpperTheory UpperTheory.V UpperTheory.V.U3
open UpperTheory.V.U3.Dat
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ)

theorem UpperTheory.V.U3.Dat.rhoK_apply {κ : Type} [CommRing κ] (r : G ℚ Ω →* GG 3 κ) (hr : HasMult D.η r) (s : G K Ω) :
    D.rhoK r hr s = (r (galEmb ℚ K Ω s)).left := by sorry
