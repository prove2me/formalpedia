-- Prove2me | solution 1 for GlobalTheory.ThK.FiniteLevelDerivatives.zfin_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:16:18.311692+00:00
-- url     : https://prove2.me/submissions/1b151919-4dc2-4eec-8bbc-854e17c4b82f

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_a3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivativeStatement
import Definitions.hex_8b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineFactorAsProductLinesStatement
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProductOfRealLinesStatement
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Theorems.hex_38.hex_e0.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_dop_add
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FiniteLevelDerivatives
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.FiniteLevelDerivatives
theorem _root_.solution {f h : GAd σ J → ℂ} (hf : IsSm σ J f) (hh : IsSm σ J h)
    (h1 : FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z f}))
    (h2 : FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z h})) :
    FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z (f + h)}) := by
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z f} ⊔
    Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z h}) (Submodule.span_le.2 ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [dop_add hz.1 hf hh]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨z, hz, rfl⟩) (Submodule.subset_span ⟨z, hz, rfl⟩)
end GlobalTheory.ThK.FiniteLevelDerivatives
