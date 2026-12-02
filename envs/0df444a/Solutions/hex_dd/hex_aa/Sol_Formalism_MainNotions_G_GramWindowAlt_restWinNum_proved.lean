-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.restWinNum_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:22:32.72043+00:00
-- url     : https://prove2.me/submissions/da565947-9382-4855-9a36-54e93011072b

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Theorems.hex_d4.hex_4f.Thm_Formalism_MainNotions_G_GramWindowAlt_clog_le_lg
import Theorems.hex_01.hex_8b.Thm_Formalism_MainNotions_G_GramWindowAlt_hx_inst
import Theorems.hex_d8.hex_cf.Thm_Formalism_MainNotions_G_GramWindowAlt_win_facts
import Theorems.hex_4a.hex_a7.Thm_Formalism_MainNotions_G_GramWindowAlt_q_num
import Theorems.hex_85.hex_7e.Thm_Formalism_MainNotions_G_GramWindowAlt_kap_facts
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_fc.hex_ce.Thm_Formalism_MainNotions_G_GramWindowAlt_eps_num
import Theorems.hex_7e.hex_6f.Thm_Formalism_MainNotions_G_GramWindowAlt_oplus_le_a
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b9.hex_a5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_eps_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
private theorem twentyfive_le_p_of_segFacts (hS : SegFacts C0 CE1 CE2 X) : (25 : ℝ) ≤ X.L.p := by
  have hm4 : (4 : ℝ) ≤ X.L.m := by exact_mod_cast hS.hF.m4
  nlinarith [hS.hF.p_ge]
private theorem bPlus_le_five_halves_mul_b' (hS : SegFacts C0 CE1 CE2 X) :
    ((X.S C0 CE1 CE2).bPlus : ℝ) ≤ 5 / 2 * X.L.b' := by
  have hmemT : ∀ x ∈ evenTops X.L.TT, x ∈ X.L.TT := fun x hx => by
    unfold evenTops at hx
    rw [Finset.mem_sort] at hx
    exact (Finset.mem_filter.mp hx).1
  have hmem : segNext X.L.TT X.j ∈ X.L.TT := by
    unfold segNext
    exact hmemT _ (List.get_mem _ _)
  exact hS.hF.bT_le _ hmem
end Formalism.MainNotions.G.GramWindowAlt
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (hS : SegFacts C0 CE1 CE2 X) (hpk : X.L.k ^ 2 * X.L.Y ^ 2 ≤ (X.L.p : ℝ)) (CM : ℝ)
    (hCM : 1 ≤ CM) : RestWinNum C0 CE1 CE2 X CM := by
  intro aTop haTop b hK J hJ
  have hF := hS.hF
  have hY1 := hS.Y1
  have hp25 := twentyfive_le_p_of_segFacts hS
  have hp1 : (1 : ℝ) < X.p := by
    show (1 : ℝ) < X.L.p
    linarith
  have hp1N : 1 < X.p := by exact_mod_cast hp1
  have ha1 : (1 : ℝ) ≤ X.L.a := hF.a1
  have ha1N : 1 ≤ X.L.a := by exact_mod_cast hF.a1
  have hm4 : (4 : ℝ) ≤ X.L.m := by exact_mod_cast hF.m4
  have hk5 : (5 : ℝ) ≤ X.L.k := by
    unfold ColumnSystems.Loc.k
    linarith
  obtain ⟨hlk, hk0, hkD⟩ := kap_facts hS CM hCM
  have hD0 : 0 < D1r C0 CE1 CE2 X CM := lt_of_lt_of_le hk0 hkD
  refine ⟨oplus_le_a hS b aTop hK, mul_nonneg (by linarith) hD0.le, ?_⟩
  obtain ⟨hWlow, hWup⟩ := win_facts hS
  have hJR : (J : ℝ) ≤ 5 / 2 * X.L.b' := (Nat.cast_le.mpr hJ).trans (bPlus_le_five_halves_mul_b' hS)
  have hb0 := hF.b0
  have hblt := hF.b_lt
  have hJa : (J : ℝ) ≤ X.L.a := by nlinarith
  have hJaN : J + 1 ≤ X.L.a + 1 := by
    have : J ≤ X.L.a := by exact_mod_cast hJa
    omega
  refine ⟨Nat.clog X.p (X.L.a + 1), hWup.trans (Nat.le_pow_clog hp1N _),
    hJaN.trans (Nat.le_pow_clog hp1N _), ?_⟩
  obtain ⟨hW0, hqY⟩ := q_num (J : ℝ) (X.winA.card : ℝ) X.L.a X.L.k X.L.Y X.L.b' X.L.p hY1 hk5 hb0 hpk hblt hJR hWlow
  have hq0 : 0 ≤ (J : ℝ) / (X.winA.card : ℝ) := div_nonneg (Nat.cast_nonneg _) hW0.le
  have hh0 : (0 : ℝ) ≤ (Nat.clog X.p (X.L.a + 1) : ℝ) := Nat.cast_nonneg _
  have hhk : (Nat.clog X.p (X.L.a + 1) : ℝ) ≤ kapS X := by
    have h1 := clog_le_lg X.p hp1N (X.L.a + 1) (by omega)
    have hr0 : (0 : ℝ) ≤ X.r := Nat.cast_nonneg _
    have hlog : Real.logb X.p ((X.L.a + 1 : ℕ) : ℝ) ≤ Real.logb X.p (8 * X.L.a + X.r) :=
      Real.logb_le_logb_of_le hp1 (by positivity) (by push_cast; linarith)
    unfold lgA at hlk
    linarith
  have hx := hx_inst hS
  have hfl : ((⌊D1r C0 CE1 CE2 X CM⌋ : ℤ) : ℝ) ≤ D1r C0 CE1 CE2 X CM := Int.floor_le _
  have hE : X.L.Y * D1r C0 CE1 CE2 X CM ≤ ((⌊X.L.Y * D1r C0 CE1 CE2 X CM⌋ : ℤ) : ℝ) + 1 :=
    (Int.lt_floor_add_one _).le
  have key := eps_num X.L.Y (D1r C0 CE1 CE2 X CM) (kapS X) ((J : ℝ) / (X.winA.card : ℝ))
    (Nat.clog X.p (X.L.a + 1) : ℝ)
    ((x0N X.p (aBig X) X.r (2 * X.s + 1) (X.S C0 CE1 CE2).t : ℝ) + (lgN X.p (aBig X) X.r : ℝ))
    ((⌊D1r C0 CE1 CE2 X CM⌋ : ℤ) : ℝ) (((⌊X.L.Y * D1r C0 CE1 CE2 X CM⌋ : ℤ) : ℝ) + 1)
    hY1 hk0 hkD hq0 hqY hh0 hhk hx hfl hE
  calc _ = (J : ℝ) / (X.winA.card : ℝ)
        + ((x0N X.p (aBig X) X.r (2 * X.s + 1) (X.S C0 CE1 CE2).t : ℝ) + (lgN X.p (aBig X) X.r : ℝ)
          + ((⌊D1r C0 CE1 CE2 X CM⌋ : ℤ) : ℝ) + (J : ℝ) / (X.winA.card : ℝ) * (Nat.clog X.p (X.L.a + 1) : ℝ))
          / (((⌊X.L.Y * D1r C0 CE1 CE2 X CM⌋ : ℤ) : ℝ) + 1) := by ring
    _ ≤ 5 / X.L.Y := key
end Formalism.MainNotions.G.GramWindowAlt
