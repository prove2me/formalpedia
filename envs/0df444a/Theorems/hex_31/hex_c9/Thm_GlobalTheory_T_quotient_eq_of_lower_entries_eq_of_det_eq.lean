-- Prove2me | Theorems.hex_31.hex_c9.Thm_GlobalTheory_T_quotient_eq_of_lower_entries_eq_of_det_eq
-- name    : GlobalTheory.T.quotient_eq_of_lower_entries_eq_of_det_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:13.298174+00:00
-- url     : https://prove2.me/theorems/31c9ee0e-05fd-5ae7-9b1d-faaaa357a3d3
-- title:
--   T: quotient eq of lower entries eq of det eq
-- statement:
--   The T construction uses the quotient eq of lower entries eq of det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientEqOfBottomRowDetAltBis.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientEqOfBottomRowDetAltBis.lean#L10-L11

import Mathlib
import Definitions.hex_df.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNxMul
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_96.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientEqOfBottomRowDetAltBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quotient_eq_of_lower_entries_eq_of_det_eq : ∀ (K : Type) [Field K] [NumberField K] (q q' : Ad3.K.GA.NQ K), (q.out : Matrix (Fin 2) (Fin 2) K) 1 0 = (q'.out : Matrix (Fin 2) (Fin 2) K) 1 0 → (q.out : Matrix (Fin 2) (Fin 2) K) 1 1 = (q'.out : Matrix (Fin 2) (Fin 2) K) 1 1 → (q.out : Matrix (Fin 2) (Fin 2) K).det = (q'.out : Matrix (Fin 2) (Fin 2) K).det → q = q' := by sorry
