-- Prove2me | Theorems.hex_28.hex_7e.Thm_P2M_PositivityTheory_SiegelWeilFormula_RD_k_nbar_conj__411dd4fa7b7c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_RD_k_nbar_conj__411dd4fa7b7c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:55:05.875913+00:00
-- url     : https://prove2.me/theorems/287efc19-7cd1-5f1c-bf79-0f27694ac6d3
-- title:
--   P2 M Positivity Theory Siegel Weil Formula RD k nbar conj  411dd4fa7b7c: P2 M Positivity Theory Siegel Weil Formula RD k nbar conj  411dd4fa7b7c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula RD k nbar conj  411dd4fa7b7c construction uses the P2 M Positivity Theory Siegel Weil Formula RD k nbar conj  411dd4fa7b7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKlocopRel.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKlocopRel.lean#L18-L21

import Definitions.hex_9b.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_NbarConj
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_7d.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopRelPf
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopRel
import Theorems.hex_3c.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_RD_nbar_conj__9aa155aa8a18
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped Matrix Classical
open NumberField MeasureTheory GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.RD
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ} (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d) (w : InfinitePlace F)

theorem P2M_PositivityTheory_SiegelWeilFormula_RD_k_nbar_conj__411dd4fa7b7c {ε : ℤˣ} {w₀ : d.G} (h : d.IsW ε w₀) : ∀ (y : GR d.n) (c : Matrix (Fin d.n) (Fin d.n) ℂ), cᴴ = c →
    mR y = nbLoc c → ∃ (y' : GR d.n) (x : Matrix (Fin d.n) (Fin d.n) ℂ), xᴴ = x ∧ mR y' = nU x ∧
      R.ι w y = w₀ * w₀ * w₀ * R.ι w y' * w₀ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«RD_k».«nbar_conj'» := P2M_PositivityTheory_SiegelWeilFormula_RD_k_nbar_conj__411dd4fa7b7c
