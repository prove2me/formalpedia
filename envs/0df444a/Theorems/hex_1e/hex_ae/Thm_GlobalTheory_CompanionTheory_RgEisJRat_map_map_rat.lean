-- Prove2me | Theorems.hex_1e.hex_ae.Thm_GlobalTheory_CompanionTheory_RgEisJRat_map_map_rat
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.map_map_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:05:26.708702+00:00
-- url     : https://prove2.me/theorems/1eae1da6-a430-5a51-8e42-9bcc4edc4491
-- title:
--   Rg Eis JRat: map map rat
-- statement:
--   The Rg Eis JRat construction uses the map map rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L149-L155

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisJRat.map_map_rat (A : Ad E R) (ν : 𝔸[F] →+* R)
    (hrat : ∀ y : F, ν (algebraMap F 𝔸[F] y) = A.i (algebraMap F E y)) (h₀ : GL (ι ⊕ ι) F) :
    Matrix.GeneralLinearGroup.map ν (Matrix.GeneralLinearGroup.map (algebraMap F 𝔸[F]) h₀) =
      Matrix.GeneralLinearGroup.map A.i (Matrix.GeneralLinearGroup.map (algebraMap F E) h₀) := by sorry
