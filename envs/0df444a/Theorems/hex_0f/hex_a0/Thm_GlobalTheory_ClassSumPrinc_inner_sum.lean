-- Prove2me | Theorems.hex_0f.hex_a0.Thm_GlobalTheory_ClassSumPrinc_inner_sum
-- name    : GlobalTheory.ClassSumPrinc.inner_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:43:43.937126+00:00
-- url     : https://prove2.me/theorems/0fa04a04-ca01-5d40-a8b6-3bc5124b9b59
-- title:
--   Class Sum Princ: inner sum
-- statement:
--   The Class Sum Princ construction uses the inner sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSumPrincipalLevelEqConstMulClassSum.lean#L37-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSumPrincipalLevelEqConstMulClassSum.lean#L37-L70

import Mathlib
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalLevelLeLevelCharactersAgreeStatement
import Definitions.hex_4c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCosetRepresentativesLevelStatement
import Definitions.hex_64.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumRegroupFinerLevelCosetsStatement
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumTermsInvariantPrincipalLevelStatement
import Definitions.hex_26.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatumStatement
import Definitions.hex_9f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumPrincipalLevelEqConstMulClassSum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.ClassSumPrinc

theorem GlobalTheory.ClassSumPrinc.inner_sum {D : D7} {S T : HSp D} (B : Base S T) (ψ : Twist D Circle) (ω : PairRep S T)
    {Fs : Finset (Bridge.Gf S)} (hF : ∀ u ∈ Fs, u ∈ B.levJ ψ) {κ : ℂ}
    (hκ : ∀ P : Links.PolF D T.rank S.rank,
      ∑ u ∈ Fs.attach, ((B.levLam ψ ⟨u.1, hF u.1 u.2⟩ : ℂˣ) : ℂ) •
        ω ((((GlobalTheory.ClassRegroup.finEquiv S).symm u.1 : GfC S) : GA D S), 1) (B.F.fock ((GlobalTheory.FlatVecSum.princ B).vecFlat ψ) P) =
      κ • B.F.fock (B.vecFlat ψ) P)
    {F : Bridge.Gf S → Links.PolF D T.rank S.rank} (hlaw : B.HasLaw ψ F) {x : GA D S} (hx : x ∈ GfC S) (g : GA D T) :
    ∑ u ∈ Fs, series B.F ω ((GlobalTheory.FlatVecSum.princ B).vecFlat ψ)
        (((GlobalTheory.ClassRegroup.finEquiv S).symm (finPt S x * u) : GfC S) : GA D S) (F (finPt S x * u)) g =
      κ * series B.F ω (B.vecFlat ψ) x (F (finPt S x)) g := by sorry
