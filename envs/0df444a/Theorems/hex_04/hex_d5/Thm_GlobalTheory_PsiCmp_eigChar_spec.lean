-- Prove2me | Theorems.hex_04.hex_d5.Thm_GlobalTheory_PsiCmp_eigChar_spec
-- name    : GlobalTheory.PsiCmp.eigChar_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:43:22.341195+00:00
-- url     : https://prove2.me/theorems/04d5e561-8527-5873-9a38-3f772cbfd615
-- title:
--   Psi Cmp: eig Char spec
-- statement:
--   The Psi Cmp construction uses the eig Char spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdditiveCharacterEqOfCommonUnipotentLevelEigenve.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdditiveCharacterEqOfCommonUnipotentLevelEigenve.lean#L63-L65

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_69.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexStabilizerEqLocalRelIndexStatement
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrimeStatement
import Definitions.hex_cd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterEqOfCommonUnipotentLevelEigenve
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.PsiCmp
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.PsiCmp.eigChar_spec {F : GAf L n → V} (hF : F ≠ 0) {κ : GAf L n} (h : κ ∈ eigSub F hF) {c : ℂ} (hc : Eig F κ c) :
    ((eigChar F hF ⟨κ, h⟩ : ℂˣ) : ℂ) = c := by sorry
