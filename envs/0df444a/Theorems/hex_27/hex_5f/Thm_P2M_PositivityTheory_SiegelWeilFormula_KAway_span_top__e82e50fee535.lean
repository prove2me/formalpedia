-- Prove2me | Theorems.hex_27.hex_5f.Thm_P2M_PositivityTheory_SiegelWeilFormula_KAway_span_top__e82e50fee535
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KAway_span_top__e82e50fee535
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:00:04.449595+00:00
-- url     : https://prove2.me/theorems/275f29fc-2e26-50e1-9c22-42e2fea6334c
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KAway span top  e82e50fee535: P2 M Positivity Theory Siegel Weil Formula KAway span top  e82e50fee535
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KAway span top  e82e50fee535 construction uses the P2 M Positivity Theory Siegel Weil Formula KAway span top  e82e50fee535 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/AlgebraMapAEInjective.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/AlgebraMapAEInjective.lean#L19-L41

import Definitions.hex_91.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SumIdemMul
import Definitions.hex_02.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AlgebraMapAEInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KAway_span_top__e82e50fee535 (hcm : IsCMExt F E σ) {n : ℕ} (ε : ℤ) (hε : ε * ε = 1)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) (hX : IsUnit X.det) :
    Ideal.span {a : AF F | ∃ g, IsEH σ ε g ∧ algebraMap (AF F) (AE F E) a =
      (X.toBlocks₁₁ - incM F g * X.toBlocks₂₁).det * cA σ (X.toBlocks₁₁ - incM F g * X.toBlocks₂₁).det} = ⊤ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KAway».«span_top'» := P2M_PositivityTheory_SiegelWeilFormula_KAway_span_top__e82e50fee535
