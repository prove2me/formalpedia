-- Prove2me | Theorems.hex_2b.hex_22.Thm_P2M_GlobalTheory_CoefInteg_prod_bound__4aefd12607d8
-- name    : P2M_GlobalTheory_CoefInteg_prod_bound__4aefd12607d8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:05.868869+00:00
-- url     : https://prove2.me/theorems/2b22fd15-c797-50ee-b1ae-af3957471470
-- title:
--   P2 M Global Theory Coef Integ prod bound  4aefd12607d8: P2 M Global Theory Coef Integ prod bound  4aefd12607d8
-- statement:
--   The P2 M Global Theory Coef Integ prod bound  4aefd12607d8 construction uses the P2 M Global Theory Coef Integ prod bound  4aefd12607d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableMatrixCoeffAdelicIsotropicPart.lean#L128-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableMatrixCoeffAdelicIsotropicPart.lean#L128-L163

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyWeilMatrixCoeffFinitePointInvariant
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_4e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableMatrixCoeffAdelicIsotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefInteg
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare
open GlobalTheory.Ker (ipO)

theorem P2M_GlobalTheory_CoefInteg_prod_bound__4aefd12607d8 {Fn Y ι : Type} [DecidableEq ι] (P : Fn → Prop) (Dop : ι → Fn → Fn) (hP : ∀ i f, P f → P (Dop i f))
    (T : Y → Fn → Fn → ℂ) (hb : ∀ f g, P f → P g → ∃ C, ∀ y, ‖T y f g‖ ≤ C) (ℓ : Y → ι → ℝ)
    (hrel : ∀ i f g y, P f → P g → |ℓ y i| * ‖T y f g‖ ≤ ‖T y (Dop i f) g‖ + ‖T y f (Dop i g)‖) (s : Finset ι) :
    ∀ f g, P f → P g → ∃ C, ∀ y, (∏ i ∈ s, (1 + ℓ y i ^ 2)) * ‖T y f g‖ ≤ C := by sorry

alias «GlobalTheory».«CoefInteg».«prod_bound₂» := P2M_GlobalTheory_CoefInteg_prod_bound__4aefd12607d8
