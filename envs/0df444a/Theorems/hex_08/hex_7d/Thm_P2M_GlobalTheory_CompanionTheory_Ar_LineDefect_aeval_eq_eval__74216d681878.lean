-- Prove2me | Theorems.hex_08.hex_7d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LineDefect_aeval_eq_eval__74216d681878
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_LineDefect_aeval_eq_eval__74216d681878
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:57.28302+00:00
-- url     : https://prove2.me/theorems/087dee54-c3b4-5a51-80a4-fe33ae438322
-- title:
--   P2 M Global Theory Companion Theory Ar Line Defect aeval eq eval  74216d681878: P2 M Global Theory Companion Theory Ar Line Defect aeval eq eval  74216d681878
-- statement:
--   The P2 M Global Theory Companion Theory Ar Line Defect aeval eq eval  74216d681878 construction uses the P2 M Global Theory Companion Theory Ar Line Defect aeval eq eval  74216d681878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionNormIsomorphicLines.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionNormIsomorphicLines.lean#L22-L26

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineDefect
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GlobalTheory_CompanionTheory_Ar_LineDefect_aeval_eq_eval__74216d681878 {σ R : Type} [CommRing R] [Algebra ℤ R] (a : σ → R) (s : MvPolynomial σ ℤ) :
    aeval a s = eval₂ (Int.castRingHom R) a s := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«LineDefect».«aeval_eq_eval₂» := P2M_GlobalTheory_CompanionTheory_Ar_LineDefect_aeval_eq_eval__74216d681878
