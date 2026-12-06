-- Prove2me | solution 1 for PositivityTheory.BCUSide.HermitianLocalForms.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:47:51.948357+00:00
-- url     : https://prove2.me/submissions/eb0b4194-7364-455f-a894-685daedf85f1

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_4e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNonsplitSignTotallyPositiveEqOne
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_FiniteRefSign
import Definitions.hex_36.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_HermitianFormLocalGlobal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField PositivityTheory.BCUSide.HermitianLocalForms
noncomputable section
open PositivityTheory PositivityTheory.BCUSide PositivityTheory.BCUSide.HermitianLocalForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.BCUSide.HermitianLocalForms
theorem _root_.solution (hU : Unr E) {w w' : Pl E} (e : w' = w) (hw : ¬ IsSplitAt w) (hw' : ¬ IsSplitAt w')
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))} (hv : w.under (𝓞 (maximalRealSubfield E)) = v) (hv' : w'.under (𝓞 (maximalRealSubfield E)) = v)
    (mw : ∀ w : Pl E, (w.adicCompletion E)[X]) {r : ℕ} (Q : SelfRecip E r) (y : v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] Fld Q)
    (h : ∃ z : (v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] Fld Q)ˣ, locPhi hU w' hw' v hv' Q (mw w') *
      ((z : v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] Fld Q) * involBase Q _ (z : v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] Fld Q)) = y) :
    ∃ z : (v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] Fld Q)ˣ, locPhi hU w hw v hv Q (mw w) *
      ((z : v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] Fld Q) * involBase Q _ (z : v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] Fld Q)) = y := by
  subst e
  exact h
end PositivityTheory.BCUSide.HermitianLocalForms
