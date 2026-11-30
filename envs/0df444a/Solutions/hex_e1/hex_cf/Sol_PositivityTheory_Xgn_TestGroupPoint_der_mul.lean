-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.der_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:07:39.532129+00:00
-- url     : https://prove2.me/submissions/279e408b-11ce-47d2-99d1-3b4638affc37

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Theorems.hex_4c.hex_16.Thm_PositivityTheory_HtPt_Rh_mem_pInt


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
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hD : IsDerAt0 _ Dv) (hW : ∀ w : W, (p : R) • w = 0) (f g h : AA.carrier)
    (e : (h : N → C) = (f : N → C) * (g : N → C)) (hf : f.1 0 ∈ pInt (C := C) R p) (hg : g.1 0 ∈ pInt (C := C) R p) :
    Dv h = 0 := by
  obtain ⟨a, ha⟩ := PositivityTheory.HtPt.Rh.mem_pInt.1 hf
  obtain ⟨b, hb⟩ := PositivityTheory.HtPt.Rh.mem_pInt.1 hg
  rw [hD f g h (a * p) (b * p) e (by rw [ha, map_mul, map_natCast]) (by rw [hb, map_mul, map_natCast]),
    mul_smul, mul_smul, hW, hW, smul_zero, smul_zero, add_zero]
end PositivityTheory.Xgn.TestGroupPoint
