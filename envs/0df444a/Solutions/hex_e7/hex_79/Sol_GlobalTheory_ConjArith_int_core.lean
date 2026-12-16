-- Prove2me | solution 1 for GlobalTheory.ConjArith.int_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:14:28.693334+00:00
-- url     : https://prove2.me/submissions/1b40474d-e073-41dc-8b34-a36669d04d9b

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_86.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionRatioDetermined
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjArith
namespace GlobalTheory.ConjArith
theorem _root_.solution {S : Type} (m n : S → ℤ)
    (h : ∀ k : ℕ, 0 < k → ∃ a : ℤ, ∃ b : ℕ, Nat.Coprime b k ∧ IsCoprime a (k : ℤ) ∧
      ∀ s, (k : ℤ) ∣ n s - a * b * m s)
    (s₀ : S) (hm : m s₀ ≠ 0) (hpos : 0 < m s₀ * n s₀) : ∀ s, n s = m s := by
  have hn : n s₀ ≠ 0 := by
    rintro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have h1 : m s₀ ∣ n s₀ := by
    obtain ⟨a, b, -, -, hk⟩ := h (m s₀).natAbs (Int.natAbs_pos.mpr hm)
    have h2 : ((m s₀).natAbs : ℤ) ∣ a * b * m s₀ :=
      Dvd.dvd.mul_left (Int.natAbs_dvd.mpr dvd_rfl) _
    have h3 := dvd_add (hk s₀) h2
    rw [sub_add_cancel] at h3
    exact Int.natAbs_dvd.mp h3
  have h2 : n s₀ ∣ m s₀ := by
    obtain ⟨a, b, hb, ha, hk⟩ := h (n s₀).natAbs (Int.natAbs_pos.mpr hn)
    have hself : ((n s₀).natAbs : ℤ) ∣ n s₀ := Int.natAbs_dvd.mpr dvd_rfl
    have h3 := dvd_sub hself (hk s₀)
    rw [sub_sub_cancel, _root_.mul_assoc] at h3
    have h4 : ((n s₀).natAbs : ℤ) ∣ b * m s₀ := ha.symm.dvd_of_dvd_mul_left h3
    have hbc : IsCoprime ((n s₀).natAbs : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hb.symm
    exact Int.natAbs_dvd.mp (hbc.dvd_of_dvd_mul_left h4)
  have heq : n s₀ = m s₀ := by
    have h5 := Int.natAbs_eq_of_dvd_dvd h1 h2
    rcases Int.natAbs_eq_natAbs_iff.mp h5 with h6 | h6
    · exact h6.symm
    · rw [h6] at hpos; nlinarith [mul_self_nonneg (m s₀)]
  intro s
  have hD : ∀ k : ℕ, 0 < k → (k : ℤ) ∣ n s * m s₀ - n s₀ * m s := by
    intro k hk
    obtain ⟨a, b, -, -, hks⟩ := h k hk
    have e : n s * m s₀ - n s₀ * m s
        = (n s - a * b * m s) * m s₀ - (n s₀ - a * b * m s₀) * m s := by ring
    rw [e]; exact dvd_sub ((hks s).mul_right _) ((hks s₀).mul_right _)
  have hD0 : n s * m s₀ - n s₀ * m s = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (hD _ (Nat.succ_pos (n s * m s₀ - n s₀ * m s).natAbs))
    rw [Int.abs_eq_natAbs]; push_cast; omega
  rw [heq] at hD0
  have h7 : n s * m s₀ = m s * m s₀ := by linarith
  exact mul_right_cancel₀ hm h7
end GlobalTheory.ConjArith
