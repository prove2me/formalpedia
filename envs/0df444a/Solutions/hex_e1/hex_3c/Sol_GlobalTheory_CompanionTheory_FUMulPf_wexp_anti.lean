-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FUMulPf.wexp_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:54:21.612483+00:00
-- url     : https://prove2.me/submissions/96e7bbdd-9b21-4a96-a33b-879e0f52d0b3

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Theorems.hex_f1.hex_a0.Thm_GlobalTheory_CompanionTheory_FUMulPf_cone_anti
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FUMulPf
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FUMulPf
theorem _root_.solution {l : Fin (n / 2) → ℤ} (hl : Cone l) : Antitone (wexp n l) := by
  have ha := cone_anti hl
  have hp := hl.2
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  unfold wexp
  by_cases h1 : i.val < n / 2
  · rw [dif_pos h1]
    by_cases h2 : j.val < n / 2
    · rw [dif_pos h2]
      exact ha (show (⟨i.val, h1⟩ : Fin (n / 2)) ≤ ⟨j.val, h2⟩ from hij')
    · rw [dif_neg h2]
      have h5 := hp ⟨i.val, h1⟩
      split_ifs with h3
      · have := hp ⟨_, h3⟩
        omega
      · omega
  · rw [dif_neg h1, dif_neg (show ¬ j.val < n / 2 by omega)]
    by_cases h3 : n - 1 - i.val < n / 2
    · have h4 : n - 1 - j.val < n / 2 := by omega
      rw [dif_pos h3, dif_pos h4]
      have := ha (show (⟨n - 1 - j.val, h4⟩ : Fin (n / 2)) ≤ ⟨n - 1 - i.val, h3⟩ from
        show n - 1 - j.val ≤ n - 1 - i.val by omega)
      omega
    · rw [dif_neg h3]
      split_ifs with h4
      · have := hp ⟨_, h4⟩
        omega
      · exact le_rfl
end GlobalTheory.CompanionTheory.FUMulPf
