-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConstTerm.continuous_pInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:34:58.20218+00:00
-- url     : https://prove2.me/submissions/88ac4bb0-1e78-4fec-8b3b-144abfc5d77c

import Definitions.hex_67.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_BlockMatrixIdentity_BlockMatOne
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl PositivityTheory.Affgl.CT Topology Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstTerm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CompanionTheory.ConstTerm
theorem _root_.solution : Continuous (pInf E) :=
  (continuous_pi fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex w)).continuous.comp (continuous_apply w)).comp
    (continuous_fst : Continuous fun x : InfiniteAdeleRing E × IsDedekindDomain.FiniteAdeleRing (𝓞 E) E => x.1)
end GlobalTheory.CompanionTheory.ConstTerm
