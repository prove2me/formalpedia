-- Prove2me | Theorems.hex_44.hex_b5.Thm_GlobalTheory_AdelicInfGlue_exists_gl_inf_components
-- name    : GlobalTheory.AdelicInfGlue.exists_gl_inf_components
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:50.07114+00:00
-- url     : https://prove2.me/theorems/44b5808e-9484-5d27-a176-1d18fcb1000c
-- title:
--   Adelic Inf Glue: exists gl inf components
-- statement:
--   The Adelic Inf Glue construction uses the exists gl inf components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanGlAdelicApproximation.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanGlAdelicApproximation.lean#L91-L97

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanGlAdelicApproximation
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.AdelicInfGlue
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdelicInfGlue.exists_gl_inf_components (m : ℕ) (g : ∀ w : InfinitePlace F, GL (Fin m) (w.Completion ⊗[F] E)) :
    ∃ a₀ : GL (Fin m) (AF F ⊗[F] E), ∀ w, Formalism.UG.bc (compInf F E w) a₀ = g w := by sorry
