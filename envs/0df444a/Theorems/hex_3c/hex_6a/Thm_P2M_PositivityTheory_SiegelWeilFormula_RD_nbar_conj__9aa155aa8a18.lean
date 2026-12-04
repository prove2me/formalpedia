-- Prove2me | Theorems.hex_3c.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_RD_nbar_conj__9aa155aa8a18
-- name    : P2M_PositivityTheory_SiegelWeilFormula_RD_nbar_conj__9aa155aa8a18
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:21:52.029719+00:00
-- url     : https://prove2.me/theorems/3c6a13b9-76be-5cad-89a3-875fa72c15f7
-- title:
--   P2 M Positivity Theory Siegel Weil Formula RD nbar conj  9aa155aa8a18: P2 M Positivity Theory Siegel Weil Formula RD nbar conj  9aa155aa8a18
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula RD nbar conj  9aa155aa8a18 construction uses the P2 M Positivity Theory Siegel Weil Formula RD nbar conj  9aa155aa8a18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/NbarConj.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/NbarConj.lean#L21-L24

import Definitions.hex_c9.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_IsLocOpOfOk
import Definitions.hex_91.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_ExistsInsW
import Definitions.hex_c9.hex_88.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_OppositeUnipotentWeylConj
import Definitions.hex_70.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocOpSt
import Definitions.hex_9b.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_NbarConj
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
open scoped Matrix Classical
open NumberField MeasureTheory GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.RD
variable {d : SD σ} (R : RD d) (w : InfinitePlace F)

theorem P2M_PositivityTheory_SiegelWeilFormula_RD_nbar_conj__9aa155aa8a18 {ε : ℤˣ} {w₀ : d.G} (h : d.IsW ε w₀) : ∀ (y : GR d.n) (c : Matrix (Fin d.n) (Fin d.n) ℂ), cᴴ = c →
    mR y = nbLoc c → ∃ (y' : GR d.n) (x : Matrix (Fin d.n) (Fin d.n) ℂ), xᴴ = x ∧ mR y' = nU x ∧
      R.ι w y = w₀ * w₀ * w₀ * R.ι w y' * w₀ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«RD».«nbar_conj'» := P2M_PositivityTheory_SiegelWeilFormula_RD_nbar_conj__9aa155aa8a18
