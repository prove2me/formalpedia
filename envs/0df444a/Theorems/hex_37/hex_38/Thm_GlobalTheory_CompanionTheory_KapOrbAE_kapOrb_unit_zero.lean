-- Prove2me | Theorems.hex_37.hex_38.Thm_GlobalTheory_CompanionTheory_KapOrbAE_kapOrb_unit_zero
-- name    : GlobalTheory.CompanionTheory.KapOrbAE.kapOrb_unit_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:58.962477+00:00
-- url     : https://prove2.me/theorems/3738c0fa-5def-5ea8-93eb-99a360473573
-- title:
--   Kap Orb AE: kap Orb unit zero
-- statement:
--   The Kap Orb AE construction uses the kap Orb unit zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitalSignAlmostEverywhere.lean#L111-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitalSignAlmostEverywhere.lean#L111-L137

import Mathlib
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_ce.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralUnitIndicatorEventuallyOneClass
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapOrbUnitEqOne
import Definitions.hex_a0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralElementCharPolyNonsplit
import Definitions.hex_04.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianFormCharPoly
import Definitions.hex_e7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsIntegralCharpolySplitPlace
import Definitions.hex_94.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSameSeparableCharpolySplitPlace
import Definitions.hex_04.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnitaryConjOfSameEllipticCharpolyInert
import Definitions.hex_79.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitalSignAlmostEverywhere
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapOrbAE
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.KapOrbAE.kapOrb_unit_zero (w : Pl E) (Q₁ Q₂ : (w.adicCompletion E)[X]) (hQ : Q₁ * Q₂ = 1) :
    kapOrb 0 w Q₁ Q₂ ((KL 0 w : Set (UL 0 w)).indicator 1) = 1 := by sorry
