-- Prove2me | Theorems.hex_40.hex_f5.Thm_GlobalTheory_GenFiniteEtale_exists_etale_away
-- name    : GlobalTheory.GenFiniteEtale.exists_etale_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:07:35.771435+00:00
-- url     : https://prove2.me/theorems/40f545ba-5996-5fe3-969b-2cb422bb09ea
-- title:
--   Gen Finite Etale: exists etale away
-- statement:
--   The Gen Finite Etale construction uses the exists etale away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAffineNeighbourhoodExists.lean#L29-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAffineNeighbourhoodExists.lean#L29-L64

import Mathlib
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_0d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAffineNeighbourhoodExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.GenFiniteEtale
variable (A B K L : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsScalarTower A B L] [IsFractionRing A K] [IsFractionRing B L] [FiniteDimensional K L]
include K L

theorem GlobalTheory.GenFiniteEtale.exists_etale_away [CharZero K] [Algebra.FinitePresentation A B] :
    ∃ h : A, h ≠ 0 ∧ ∀ (B' : Type) [CommRing B'] [Algebra B B'] [Algebra A B'] [IsScalarTower A B B']
      [IsLocalization.Away (algebraMap A B h) B'], Algebra.Etale A B' := by sorry
