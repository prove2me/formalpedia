-- Prove2me | Theorems.hex_08.hex_cd.Thm_GlobalTheory_ConcatStep_abs_lgOf_single_sub_le
-- name    : GlobalTheory.ConcatStep.abs_lgOf_single_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:52.6113+00:00
-- url     : https://prove2.me/theorems/08cd3659-3424-5667-8aaa-4ea649a19323
-- title:
--   Concat Step: abs lg Of single sub le
-- statement:
--   The Concat Step construction uses the abs lg Of single sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LetterHeightDifferenceBounded.lean#L264-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LetterHeightDifferenceBounded.lean#L264-L276

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFrames
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LetterHeightDifferenceBounded
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.ShFam.Pad.LieScale GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ConcatStep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.ConcatStep.abs_lgOf_single_sub_le {Dw : Datum H} {l : Level H} {c : Coeff l} {Xo : Moduli Dw l} {O : Type} [CommRing O]
    {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
    (a a' : Sym E) (he : expo Dw (Finsupp.single a 1) = expo Dw (Finsupp.single a' 1))
    (v : HeightOneSpectrum (𝓞 F)) (ε : Ext v) (y : AlgPt Y.Y) (hp : (resP v).Prime) (B : ℝ)
    (h : ∀ (_ : Fact (resP v).Prime) (_ : IsUltrametricDist ℂ_[resP v]) (R : Type) [CommRing R] (φ : c.F →+* R) (x₀ : Sp R ⟶ Z.X) (f : EigFrame Z φ x₀)
      (ψ : R →+* ℂ_[resP v]),
      |lnStep Z.t (spMap ψ ≫ x₀) (fun τ i => spMap (dualMap ψ) ≫ f.v τ i) (resP v) (a.1 (resP v)) a.2.2 -
        lnStep Z.t (spMap ψ ≫ x₀) (fun τ i => spMap (dualMap ψ) ≫ f.v τ i) (resP v) (a'.1 (resP v)) a'.2.2| ≤ B) :
    |lgOf Y (Finsupp.single a 1) v ε y - lgOf Y (Finsupp.single a' 1) v ε y| ≤
      |Real.log (ε.w (resP v)) / Real.log (resP v)| * B := by sorry
