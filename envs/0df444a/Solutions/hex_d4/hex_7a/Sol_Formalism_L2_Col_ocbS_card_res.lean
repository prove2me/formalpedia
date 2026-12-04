-- Prove2me | solution 1 for Formalism.L2.Col.ocbS_card_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:57:20.618927+00:00
-- url     : https://prove2.me/submissions/09355be4-4bbd-44b3-a0eb-7e6b2a29f8da

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_f2.hex_a7.Thm_Formalism_L2_Col_ocbS_charP
import Theorems.hex_70.hex_71.Thm_Formalism_L2_Col_ocbS_natCast_surj
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hp : q.Prime) (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q) {M : ℕ}
    (hM : 1 ≤ M) (ρ : 𝓞 E ⧸ P.asIdeal) :
    ((Finset.range (q ^ M)).filter (fun i => ((i : ℕ) : 𝓞 E ⧸ P.asIdeal) = ρ)).card = q ^ (M - 1) := by
  classical
  obtain ⟨ρ₀, hρ₀, rfl⟩ := ocbS_natCast_surj hq hp hcard ρ
  haveI := ocbS_charP hq hp
  have key : ∀ i : ℕ, ((i : ℕ) : 𝓞 E ⧸ P.asIdeal) = ((ρ₀ : ℕ) : 𝓞 E ⧸ P.asIdeal) ↔ i % q = ρ₀ := by
    intro i
    rw [CharP.natCast_eq_natCast (𝓞 E ⧸ P.asIdeal) q, Nat.ModEq, Nat.mod_eq_of_lt hρ₀]
  have hq1 : 0 < q := hp.pos
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  symm
  rw [← Finset.card_range (q ^ M')]
  refine Finset.card_bij (fun j _ => ρ₀ + q * j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range, key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ₀]
    refine ⟨?_, rfl⟩
    calc ρ₀ + q * j < q + q * j := by omega
      _ = q * (j + 1) := by ring
      _ ≤ q * q ^ M' := Nat.mul_le_mul (le_refl q) hj
      _ = q ^ (M' + 1) := by ring
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hq1 (Nat.add_left_cancel h)
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range, key] at hi
    refine ⟨i / q, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hq1]
      calc i < q ^ (M' + 1) := hi.1
        _ = q ^ M' * q := by ring
    · have := Nat.mod_add_div i q
      rw [hi.2] at this
      exact this
end Formalism.L2.Col
