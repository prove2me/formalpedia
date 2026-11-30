-- Prove2me | Theorems.hex_0c.hex_2d.Thm_GlobalTheory_T_square_integrable_of_hecke_spectral
-- name    : GlobalTheory.T.square_integrable_of_hecke_spectral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:28.201253+00:00
-- url     : https://prove2.me/theorems/0c2d0c80-e11b-5d8b-92da-246eee10bfda
-- title:
--   T: square integrable of hecke spectral
-- statement:
--   The T construction uses the square integrable of hecke spectral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableOfHeckeSpectralStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableOfHeckeSpectralStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2f.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectral
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_d7.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.square_integrable_of_hecke_spectral : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible → IsAdmissible π → Zls.UnitaryCentral π → Zls.HeckeSpectral π → IsSqIntCoeff π := by sorry
