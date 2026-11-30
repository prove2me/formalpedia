-- Prove2me | Theorems.hex_03.hex_cb.Thm_PositivityTheory_Xgn_TestGroupPoint_der_mon
-- name    : PositivityTheory.Xgn.TestGroupPoint.der_mon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:58:23.030905+00:00
-- url     : https://prove2.me/theorems/03cbe1fa-e741-5830-9859-d38c32686ccd
-- title:
--   Test Group Point: der mon
-- statement:
--   The Test Group Point construction uses the der mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MulMemPInt.lean#L152-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MulMemPInt.lean#L152-L189

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Theorems.hex_3e.hex_75.Thm_PositivityTheory_HtPt_Ra_monomialCount_prod_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
variable {W : Type} [AddCommGroup W] [Module R W] {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
  {AA : HopfOrder (C := C) R N} {Dv : AA.carrier →ₗ[R] W}
omit [Fact p.Prime] [IsAlgClosed C] [CharZero C]

theorem PositivityTheory.Xgn.TestGroupPoint.der_mon (hD : IsDerAt0 _ Dv) (hW : ∀ w : W, (p : R) • w = 0) (X : I → N → C) (hX : ∀ j, X j ∈ AA.carrier)
    (h0 : ∀ j, X j 0 ∈ pInt (C := C) R p) (n : I → ℕ) :
    Dv ⟨_, monomialCount_prod_pow_mem AA X hX n⟩ = 0 ∨ ∃ j, n = Pi.single j 1 := by sorry
