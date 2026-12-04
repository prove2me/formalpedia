-- Prove2me | Theorems.hex_38.hex_7e.Thm_PositivityTheory_SiegelWeilFormula_kfour_wA_inFrame
-- name    : PositivityTheory.SiegelWeilFormula.kfour.wA_inFrame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:43.735902+00:00
-- url     : https://prove2.me/theorems/387eb17a-3774-5f8f-899a-76b8578b24bb
-- title:
--   kfour: w A in Frame
-- statement:
--   The kfour construction uses the w A in Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/WeylElementTransposeMul.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/WeylElementTransposeMul.lean#L81-L91

import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Definitions.hex_a3.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_WeylElementTransposeMul
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.kfour.wA_inFrame {b : GL (Fin n ⊕ Fin n) E} {ε : ℤˣ} (hε : b.1ᵀ * dbl Y.J * b.1.map σ = w0 E n ε) :
    inFrame b (wA σ Y b ε hε) = Matrix.fromBlocks 0 1 (((ε : ℤ) : AE F E) • 1) 0 := by sorry
