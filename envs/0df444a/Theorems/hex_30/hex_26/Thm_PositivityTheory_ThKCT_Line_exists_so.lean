-- Prove2me | Theorems.hex_30.hex_26.Thm_PositivityTheory_ThKCT_Line_exists_so
-- name    : PositivityTheory.ThKCT.Line.exists_so
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:14:47.428159+00:00
-- url     : https://prove2.me/theorems/30260725-1b27-5848-93b3-988f42b61a9d
-- title:
--   Line: exists so
-- statement:
--   The Line construction uses the exists so property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/LineInt.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/LineInt.lean#L38-L54

import Definitions.hex_58.hex_ff.Def_Development_WeilBound_ThetaLifts_SmallCones_NormPiInfSmul
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_ef.hex_6f.Def_Development_WeilBound_ThetaLifts_SmallCones_LineInt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Ad PositivityTheory.ThKEst
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKCT.Line
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKCT.Line.exists_so {B : Base F E} {M : Model σ X W} (hM : M.IsGood B.ψ) {ι : Type} [Fintype ι]
    (φ : ι → (Fin n × Fin d → Af F) → ℂ) : ∃ φ' : ι → (Fin n × Fin d → Af F) → ℂ, (∀ i, φ' i ∈ soFin B M) ∧
      ∀ g : ι → SInf F (Fin n × Fin d), ∑ i, pureA F (g i) (φ i) ∈ M.So B.ψ B.τ₁ →
        ∑ i, pureA F (g i) (φ i) = ∑ i, pureA F (g i) (φ' i) := by sorry
