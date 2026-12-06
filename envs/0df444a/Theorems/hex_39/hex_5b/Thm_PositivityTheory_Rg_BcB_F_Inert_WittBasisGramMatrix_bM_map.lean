-- Prove2me | Theorems.hex_39.hex_5b.Thm_PositivityTheory_Rg_BcB_F_Inert_WittBasisGramMatrix_bM_map
-- name    : PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix.bM_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:18:42.396334+00:00
-- url     : https://prove2.me/theorems/395b703d-f9a7-55d8-b0c4-b616d740d65f
-- title:
--   Witt Basis Gram Matrix: b M map
-- statement:
--   The Witt Basis Gram Matrix construction uses the b M map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/AntiJMulSelf.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/AntiJMulSelf.lean#L42-L45

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_64.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_a0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralElementCharPolyNonsplit
import Definitions.hex_6d.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_AntiJMulSelf
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix
variable {R : Type} [CommRing R]

theorem PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix.bM_map {n : ℕ} (σ : R →+* R) (d₁ d₂ : Fin n → R) (i j : Fin n) :
    σ (bM d₁ d₂ i j) = (if i = j then σ (d₁ i) else 0) + (if i = Fin.rev j then σ (d₂ i) else 0) := by sorry
