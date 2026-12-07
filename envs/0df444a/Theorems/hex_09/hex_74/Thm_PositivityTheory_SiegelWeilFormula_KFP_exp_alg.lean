-- Prove2me | Theorems.hex_09.hex_74.Thm_PositivityTheory_SiegelWeilFormula_KFP_exp_alg
-- name    : PositivityTheory.SiegelWeilFormula.KFP.exp_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:07:21.910539+00:00
-- url     : https://prove2.me/theorems/09746f82-6ff2-5db5-8146-9e1d7ab471b3
-- title:
--   KFP: exp alg
-- statement:
--   The KFP construction uses the exp alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/ExpAlg.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/ExpAlg.lean#L13-L24

import Definitions.hex_7c.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_NormAddSmulSq
import Definitions.hex_4b.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_ExpAlg
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KFP.exp_alg (s t N a U : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * s * t * N - 4 * Real.pi * Complex.I * t * (a + s * N) +
      ((-(2 * Real.pi * (U + 2 * s * a + s ^ 2 * N)) : ℝ) : ℂ)) =
      ((Real.exp (-(1 / (16 * Real.pi) * (s ^ 2 + t ^ 2) * (16 * Real.pi ^ 2 * N))) : ℝ) : ℂ) *
        (Complex.exp (-((s + t * Complex.I) ^ 2 * ((16 * Real.pi ^ 2 * N : ℝ) : ℂ) / (16 * Real.pi))) *
          ((Real.exp (-(2 * Real.pi * U)) : ℝ) : ℂ) * Complex.exp ((s + t * Complex.I) * ((-(4 * Real.pi) * a : ℝ) : ℂ))) := by sorry
