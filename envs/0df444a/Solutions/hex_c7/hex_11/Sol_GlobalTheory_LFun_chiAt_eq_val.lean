-- Prove2me | solution 1 for GlobalTheory.LFun.chiAt_eq_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:03.087025+00:00
-- url     : https://prove2.me/submissions/ab6e5609-d4d1-401c-8396-d637bd528194

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Theorems.hex_57.hex_7e.Thm_GlobalTheory_LFun_EulerTie_exists_of_isUnifIdele
import Theorems.hex_86.hex_97.Thm_GlobalTheory_LFun_isUnramAt_iff_unrAt
import Theorems.hex_7f.hex_0c.Thm_GlobalTheory_CMPrimeIdele_exists_isUnifIdele
import Theorems.hex_af.hex_1a.Thm_GlobalTheory_LFun_UnrAt_locChar_eq_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open EulerTie
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.LFun
theorem _root_.solution (hσ : IsCMExt F E σ) {χ : (AE F E)ˣ →* Circle} {P : HeightOneSpectrum (𝓞 E)} (h : UnrAt χ P) :
    chiAt σ χ P = (val χ P : ℂ) := by
  have hc : IsUnramAt σ χ P ∧ ∃ x, IsUnifIdele σ P x := ⟨(isUnramAt_iff_unrAt hσ χ P).2 h, exists_isUnifIdele hσ P⟩
  obtain ⟨u, hu, e⟩ := exists_of_isUnifIdele hc.2.choose_spec
  rw [chiAt, dif_pos hc, e, ← h.locChar_eq_val hu]
  rfl
end GlobalTheory.LFun
