-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SD.cov_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:24:27.978492+00:00
-- url     : https://prove2.me/submissions/92e079bd-8cfe-4754-9165-ab0d32c7a0f8

import Definitions.hex_91.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_ExistsInsW
import Definitions.hex_11.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_CovSplit
import Definitions.hex_10.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_CovSplit
import Theorems.hex_78.hex_aa.Thm_PositivityTheory_SiegelWeilFormula_KFock_cov_split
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.SD
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.SD
theorem _root_.solution (w : InfinitePlace F) (ins : Matrix (Fin d.m) (Fin d.n) ℂ → Mx F E d.m d.n)
    (hins : ∀ M, d.cw w (ins M) = M ∧ (∀ w', w' ≠ w → d.cw w' (ins M) = 0) ∧ finOne F • ins M = 0)
    (ν : Measure (Mx F E d.m d.n)) (hν : d.IsCov ν) :
    (∀ f ∈ d.schM, Integrable f ν) ∧ ∃ (c : ℝ) (ν₀ : Measure (d.restW w)), 0 < c ∧
      ∀ G : Mx F E d.m d.n → ℂ, Integrable G ν →
        ∫ X, G X ∂ν = c * ∫ v : Fin d.m → Fin d.n → ℂ, ∫ Z : d.restW w, G (ins (Matrix.of v) + Z.1) ∂ν₀ :=
  KFock.cov_split d w ins hins ν hν
end PositivityTheory.SiegelWeilFormula.SD
