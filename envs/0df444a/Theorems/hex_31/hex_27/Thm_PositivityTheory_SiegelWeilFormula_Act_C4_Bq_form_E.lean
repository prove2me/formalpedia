-- Prove2me | Theorems.hex_31.hex_27.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_form_E
-- name    : PositivityTheory.SiegelWeilFormula.Act.C4.Bq.form_E
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:07:31.563393+00:00
-- url     : https://prove2.me/theorems/3127bacc-e3f7-5bca-aa5b-22ae87f622a6
-- title:
--   Bq: form E
-- statement:
--   The Bq construction uses the form E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ParabolicBlockForms/LagrangianConditionParabolicMul.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ParabolicBlockForms/LagrangianConditionParabolicMul.lean#L27-L32

import Definitions.hex_fc.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_QE
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Definitions.hex_0c.hex_97.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_LagrangianConditionParabolicMul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_42.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C4
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)
open PositivityTheory.SiegelWeilFormula.Act.C4.Bq

theorem PositivityTheory.SiegelWeilFormula.Act.C4.Bq.form_E {n : ℕ} {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E} {ε : ℤˣ} (hb : kfour.FrameEq σ Y b ε) (g : G2 σ Y)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} (hM : inFrame b g = incM F M) :
    Mᵀ * QE n ε * M.map σ = QE n ε := by sorry
