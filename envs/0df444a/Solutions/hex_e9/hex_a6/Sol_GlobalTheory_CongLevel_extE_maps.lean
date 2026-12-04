-- Prove2me | solution 1 for GlobalTheory.CongLevel.extE_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:12:27.427654+00:00
-- url     : https://prove2.me/submissions/abc5873f-66a4-4706-a12f-18120ce53746

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Theorems.hex_0a.hex_99.Thm_GlobalTheory_CongLevel_extE_apply
import Theorems.hex_8a.hex_14.Thm_GlobalTheory_CongLevel_inX_mem_lamY
import Theorems.hex_c3.hex_34.Thm_GlobalTheory_CongLevel_resX_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
namespace GlobalTheory.CongLevel
theorem _root_.solution {n : ℕ} (c : ℕ) (ex : ℕ → ℕ) (κ : Sp E n ≃ₗ[E] Sp E n) (hκ : κ ∈ GLint E n P)
    (v : Sp E (n + c)) (hv : v ∈ LocE.lamY P q n c ex) : extE c κ v ∈ LocE.lamY P q n c ex := by
  rw [extE_apply]
  have h := resX_mem P q c ex v hv
  exact add_mem hv (inX_mem_lamY P q c ex _ (sub_mem ((hκ _).2 h) h))
end GlobalTheory.CongLevel
