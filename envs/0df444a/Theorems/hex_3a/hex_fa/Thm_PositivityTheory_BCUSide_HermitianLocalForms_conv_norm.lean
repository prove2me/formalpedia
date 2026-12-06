-- Prove2me | Theorems.hex_3a.hex_fa.Thm_PositivityTheory_BCUSide_HermitianLocalForms_conv_norm
-- name    : PositivityTheory.BCUSide.HermitianLocalForms.conv_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:46:30.238489+00:00
-- url     : https://prove2.me/theorems/3afafe8d-80ce-5d00-b613-b7f4cf1b77fb
-- title:
--   Hermitian Local Forms: conv norm
-- statement:
--   The Hermitian Local Forms construction uses the conv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/HermitianFormLocalGlobal.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/HermitianFormLocalGlobal.lean#L33-L57

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_4e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNonsplitSignTotallyPositiveEqOne
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_FiniteRefSign
import Definitions.hex_36.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_HermitianFormLocalGlobal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem PositivityTheory.BCUSide.HermitianLocalForms.conv_norm {r : ℕ} (Q : SelfRecip E r) {θ : E} (hθ0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ)
    {d : plus Q} (hd : (d : Fld Q) = algebraMap E _ θ * algebraMap E _ θ)
    (k : Type) [Field k] [Algebra (maximalRealSubfield E) k] (a : (k ⊗[(maximalRealSubfield E)] plus Q)ˣ) (t : (plus Q)ˣ)
    (h : GlobalTheory.TraceClasses.IsValue (1 ⊗ₜ d) ((a : k ⊗[(maximalRealSubfield E)] plus Q) * (1 ⊗ₜ ((t : plus Q))⁻¹))) :
    ∃ z : (k ⊗[(maximalRealSubfield E)] Fld Q)ˣ, inclPlus Q k (a : k ⊗[(maximalRealSubfield E)] plus Q) *
      ((z : k ⊗[(maximalRealSubfield E)] Fld Q) * involBase Q k (z : k ⊗[(maximalRealSubfield E)] Fld Q)) = (1 : k) ⊗ₜ (((t : plus Q) : Fld Q)) := by sorry
