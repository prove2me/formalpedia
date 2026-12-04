-- Prove2me | solution 1 for GlobalTheory.Survey.CoverPinCounterexample.prime_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:21:27.055685+00:00
-- url     : https://prove2.me/submissions/ef19baef-efd1-4ba2-b52d-2c89d785881c

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Theorems.hex_d3.hex_29.Thm_GlobalTheory_Survey_CoverPinCounterexample_pd_mem
import Theorems.hex_02.hex_b9.Thm_GlobalTheory_Survey_CoverPinCounterexample_not_both
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_27.Thm_GlobalTheory_CoeffRingTest_zeta_mem_of_dvd
import Theorems.hex_37.hex_95.Thm_GlobalTheory_CoeffRingTest_zeta_pd_mem
import Theorems.hex_78.hex_0f.Thm_GlobalTheory_CoeffRingTest_zeta_prim
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_LevelCoverDatum_pd_pos
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {n : ℕ}
variable {Xo c}
namespace GlobalTheory.Survey.CoverPinCounterexample
theorem _root_.solution (d : DeltaDat Xo c n) (h : d.IsLev) {P : Ideal (𝓞 E)} (hP : P ≠ ⊤) (hI : d.I ≤ P) {q : ℕ}
    (hq : q.Prime) (hqP : (q : 𝓞 E) ∈ P) : q ∣ d.pd ∧ zeta q ∈ c.F ∧ q - 1 ≤ Module.finrank ℚ c.F := by
  have h1 : q ∣ d.pd := by
    by_contra hne
    exact not_both ((Nat.Prime.coprime_iff_not_dvd hq).2 hne) hP hqP (pd_mem d h hI)
  have h2 : zeta q ∈ c.F := GlobalTheory.CoeffRingTest.zeta_mem_of_dvd (GlobalTheory.LevelCoverDatum.pd_pos d h).ne' h1
    (GlobalTheory.CoeffRingTest.zeta_pd_mem d h)
  refine ⟨h1, h2, ?_⟩
  have := c.fin
  have hle : (minpoly ℚ (⟨_, h2⟩ : c.F)).natDegree ≤ Module.finrank ℚ c.F := minpoly.natDegree_le _
  have he : minpoly ℚ (zeta q) = minpoly ℚ (⟨_, h2⟩ : c.F) :=
    minpoly.algHom_eq c.F.val Subtype.val_injective (⟨_, h2⟩ : c.F)
  rwa [← he, ← Polynomial.cyclotomic_eq_minpoly_rat (GlobalTheory.CoeffRingTest.zeta_prim hq.ne_zero) hq.pos,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime hq] at hle
end GlobalTheory.Survey.CoverPinCounterexample
