-- Prove2me | solution 2 for GlobalTheory.TrEll.RealTorus.ext_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:25:06.178377+00:00
-- url     : https://prove2.me/submissions/0dc5e01e-f3a0-4a47-84b2-6af08ad857a6

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CxRootsInjective
import Definitions.hex_9a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletionTensorAllRootsMapBijectiveCmStatement
import Definitions.hex_ed.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusFieldComplexRootsNormEqOneCompactStatement
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryTorusRealPlaceTensorEqComplexPow
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RealTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  (P : PPol σ r) {w : InfinitePlace F} (τ : EmbOver E w)
namespace GlobalTheory.TrEll.RealTorus
theorem _root_.solution (a : w.Completion) (hw : w.IsReal) :
    conj (InfinitePlace.Completion.extensionEmbedding w a) = InfinitePlace.Completion.extensionEmbedding w a := by

  rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw a, Complex.conj_ofReal]
end GlobalTheory.TrEll.RealTorus
