-- Prove2me | solution 1 for Formalism.L2.Col.card_MramH_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:10:20.650472+00:00
-- url     : https://prove2.me/submissions/fccb702d-560e-4e48-9c0a-1d5f1caf6915

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_23.hex_7d.Thm_Formalism_L2_Col_card_Mu0H
import Theorems.hex_c8.hex_23.Thm_Formalism_L2_Col_card_MramH
import Theorems.hex_b9.hex_79.Thm_Formalism_L2_Col_finrank_MramV_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (hT : 2 < Pr.T u) :
    (Fintype.card (MramH W Ch hX u).ι : ℝ) =
      (Fintype.card (Mu0H W Ch hX u).ι : ℝ) * (1 - 1 / ((Pr.T u : ℝ) - 1)) ^ X.f := by
  rw [card_Mu0H, card_MramH]
  have h1 := finrank_MramV_mul W Ch hX hPr hbig u
  have h2 : ((finrank X.K (MramV W Ch u) : ℕ) : ℝ) * ((Pr.T u : ℝ) - 1) ^ X.f =
      ((finrank X.K (MfV W Ch u) : ℕ) : ℝ) * ((Pr.T u : ℝ) - 2) ^ X.f := by
    have := congrArg (Nat.cast : ℕ → ℝ) h1
    push_cast [Nat.cast_sub (show 1 ≤ Pr.T u by omega), Nat.cast_sub (show 2 ≤ Pr.T u by omega)] at this
    exact this
  have hT1 : ((Pr.T u : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) < (Pr.T u : ℝ) := by exact_mod_cast hT
    linarith
  have h3 : (1 - 1 / ((Pr.T u : ℝ) - 1)) = ((Pr.T u : ℝ) - 2) / ((Pr.T u : ℝ) - 1) := by
    field_simp
    ring
  rw [h3, div_pow, ← mul_div_assoc, ← h2, mul_div_assoc, div_self (pow_ne_zero _ hT1), mul_one]
end Formalism.L2.Col
