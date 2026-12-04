-- Prove2me | Theorems.hex_26.hex_88.Thm_GlobalTheory_HolDict_BackHol_holSec_of_isSec
-- name    : GlobalTheory.HolDict.BackHol.holSec_of_isSec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:36:41.910167+00:00
-- url     : https://prove2.me/theorems/26887f47-5cbf-59e2-b75f-a1d430876be4
-- title:
--   Back Hol: hol Sec of is Sec
-- statement:
--   The Back Hol construction uses the hol Sec of is Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAdelicFormOfBoundedSection.lean#L129-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAdelicFormOfBoundedSection.lean#L129-L183

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitaryStatement
import Definitions.hex_6d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BackHol
variable {D : D7}
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.HolDict.BackHol.holSec_of_isSec {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (X : Data E n) (la : Wt X.Ψ n)
    (P : Frame X.Ψ n → ℂ) (hP : X.IsSec la P) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ X.Ψ) (Hm : ι → Mt n)
    (q : ι → ℕ) (A : ι → Mt n)
    (hA : ∀ x ∈ frDoms Hm q, trFr e A x ∈ X.dom)
    (m : ι → ℤ) (w : ι → Fin n → ℤ) (hw : ∀ ρ a, w ρ a = la (e ρ) a + m ρ) (κ : ℂ) :
    HolSec Hm q w fun x => κ * (∏ ρ, (Matrix.of (x ρ)).det ^ m ρ) *
      P (trFr e A x) := by sorry
