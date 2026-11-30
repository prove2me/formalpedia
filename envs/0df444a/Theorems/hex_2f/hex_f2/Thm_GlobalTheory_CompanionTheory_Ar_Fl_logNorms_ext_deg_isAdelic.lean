-- Prove2me | Theorems.hex_2f.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Fl_logNorms_ext_deg_isAdelic
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.logNorms_ext_deg_isAdelic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:28.702691+00:00
-- url     : https://prove2.me/theorems/2ff2f0db-501f-4e01-a9a0-bfdb7db29998
-- title:
--   Fl: log Norms ext deg is Adelic
-- statement:
--   The Fl construction uses the log Norms ext deg is Adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsExtDegreeAdelic.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsExtDegreeAdelic.lean#L9-L10

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_03.hex_be.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NBasic
import Definitions.hex_5a.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl

theorem GlobalTheory.CompanionTheory.Ar.Fl.logNorms_ext_deg_isAdelic : ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (f : k →+* k') (N : LogNorms k), (N.ext f).deg = N.deg ∧ ((N.ext f).IsAdelic ↔ N.IsAdelic) := by sorry
