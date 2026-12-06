-- Prove2me | Theorems.hex_0a.hex_42.Thm_GlobalTheory_SrcDoubleCoset_unfoldedDatum_ne_zero_of_doubleCoset_source
-- name    : GlobalTheory.SrcDoubleCoset.unfoldedDatum_ne_zero_of_doubleCoset_source
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:16:23.710764+00:00
-- url     : https://prove2.me/theorems/0a42cd38-11ca-5446-9e4f-206fc49f0e10
-- title:
--   Src Double Coset: unfolded Datum ne zero of double Coset source
-- statement:
--   The Src Double Coset construction uses the unfolded Datum ne zero of double Coset source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnfoldedDatumNeZeroIffDoubleCoset.lean#L171-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnfoldedDatumNeZeroIffDoubleCoset.lean#L171-L287

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_5c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedDatumNeZeroIffDoubleCoset
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.SrcDoubleCoset
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}

theorem GlobalTheory.SrcDoubleCoset.unfoldedDatum_ne_zero_of_doubleCoset_source (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
    (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) {a₁ a₂ : AutY X R i} {h : AutY X R (i + 1)}
    (ha₁ : a₁ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1)) (ha₂ : a₂ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1))
    (hh : h ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) (i + 1) P.1)) {r κ : AutY X R i}
    (hr : r ∈ Loc.R1 X.E (R.N i) (cOf R i)) (hκ : κ ∈ Jat (Pr := Pr) cst.sharp i P.1) (e : a₂ = r * a₁ * κ)
    (H : FiniteSumNonzeroLargeDepth Ch sel mu cst i P a₂ h) : FiniteSumNonzeroLargeDepth Ch sel mu cst i P a₁ h := by sorry
