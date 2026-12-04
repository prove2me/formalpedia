-- Prove2me | Theorems.hex_43.hex_20.Thm_P2M_PositivityTheory_RgFd_sigLam_coe__ac84c4568682
-- name    : P2M_PositivityTheory_RgFd_sigLam_coe__ac84c4568682
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:00:17.361484+00:00
-- url     : https://prove2.me/theorems/4320ea0f-277a-5b39-a52e-16c55dda040c
-- title:
--   P2 M Positivity Theory Rg Fd sig Lam coe  ac84c4568682: P2 M Positivity Theory Rg Fd sig Lam coe  ac84c4568682
-- statement:
--   The P2 M Positivity Theory Rg Fd sig Lam coe  ac84c4568682 construction uses the P2 M Positivity Theory Rg Fd sig Lam coe  ac84c4568682 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/KTypeRanges/KmapZero.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/KTypeRanges/KmapZero.lean#L17-L24

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_32.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_KTypeRanges_KmapZero
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7

theorem P2M_PositivityTheory_RgFd_sigLam_coe__ac84c4568682 (hS : HlamStable) {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} (hP : IsPsiFor ε lam T Ψ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) (x : Hlam ε Ψ T.w) :
    ((sigLam ε Ψ T.w g x : Hlam ε Ψ T.w) : L2 ε) = rreg ε g x := by sorry

alias «PositivityTheory».«RgFd».«sigLam_coe'» := P2M_PositivityTheory_RgFd_sigLam_coe__ac84c4568682
