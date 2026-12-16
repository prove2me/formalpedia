-- Prove2me | Theorems.hex_3c.hex_54.Thm_GlobalTheory_ThKZFinSmall_dop_add
-- name    : GlobalTheory.ThKZFinSmall.dop_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:24:14.339402+00:00
-- url     : https://prove2.me/theorems/3c54749d-8dc7-5182-a23c-beab4f5664e6
-- title:
--   Th KZFin Small: dop add
-- statement:
--   The Th KZFin Small construction uses the dop add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelCenterFinite.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelCenterFinite.lean#L18-L25

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_52.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinear
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecompositionStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPointsStatement
import Definitions.hex_b3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModuleFiniteRankStatement
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaImaginaryScalarStatement
import Definitions.hex_60.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaImaginaryVanishStatement
import Definitions.hex_83.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelCenterFinite
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2c.hex_f2.Thm_GlobalTheory_UAut_dop_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThKZFinSmall
open GlobalTheory.WeakHolFamily

theorem GlobalTheory.ThKZFinSmall.dop_add {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {z : List (ℝ → GAd σ J) →₀ ℂ} (hz : ∀ l ∈ z.support, ∀ γ ∈ l, IsRealLine σ J γ)
    {f h : GAd σ J → ℂ} (hf : IsSm σ J f) (hh : IsSm σ J h) : dop z (f + h) = dop z f + dop z h := by sorry
