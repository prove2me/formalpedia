-- Prove2me | Theorems.hex_33.hex_82.Thm_GlobalTheory_RawLift_Eu_localCoefficient_fiber_sum_eq
-- name    : GlobalTheory.RawLift.Eu.localCoefficient_fiber_sum_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:12:26.497706+00:00
-- url     : https://prove2.me/theorems/3382248d-a9db-5dda-ac00-b9d8e2f0e1f6
-- title:
--   Eu: local Coefficient fiber sum eq
-- statement:
--   The Eu construction uses the local Coefficient fiber sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RightTranslateOperatorMulLocalOperatorHasSum.lean#L239-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RightTranslateOperatorMulLocalOperatorHasSum.lean#L239-L288

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Eu
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000

theorem GlobalTheory.RawLift.Eu.localCoefficient_fiber_sum_eq {R : RealDat D A Ks} {i : Fin D.R.m} {t : T} (hTL : TransLaws R i) (hLF : LevFix R i t)
    {μ : Measure (WO (Vc D i) (Wc D i))} {𝓕 : Set (WO (Vc D i) (Wc D i))}
    (hleft : ∀ k ∈ levW R i, ∀ g, coef R i t μ 𝓕 (k * g) = coef R i t μ 𝓕 g)
    {v : HeightOneSpectrum (𝓞 D.host.F)} (hf : IsFinIdem D v (fid D v))
    (C : Quotient (dcSetoid R i v) → Finset (GA D (Wc D i)))
    (hCs : ∀ b, ∀ δ ∈ C b, SuppF (Wc D i) (fid D v) δ)
    (hC : ∀ b, IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) (fid D v) k} (rep (Quotient.out b)) (C b))
    {γ : GA D (Wc D i)} (hγ : γ ∈ GfC (Wc D i)) (b : Quotient (dcSetoid R i v)) :
    ∑ δ : ↥(C b), acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) • Bop R i (γ * rep (dcMap C hCs hC ⟨b, δ⟩)) =
      ∑ δ : ↥(C b), Bop R i γ * (acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) • Bop R i (rep (dcMap C hCs hC ⟨b, δ⟩))) := by sorry
