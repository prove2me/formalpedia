-- Prove2me | Theorems.hex_06.hex_01.Thm_GlobalTheory_ExtTheta_isoTyp_congr
-- name    : GlobalTheory.ExtTheta.isoTyp_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:51.769162+00:00
-- url     : https://prove2.me/theorems/0601b50e-6e33-50ce-a88b-67ded5df30bf
-- title:
--   Ext Theta: iso Typ congr
-- statement:
--   The Ext Theta construction uses the iso Typ congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenConductor.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenConductor.lean#L16-L22

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.ExtTheta
variable {D : D7}

theorem GlobalTheory.ExtTheta.isoTyp_congr {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type}
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GQ L n) W) {S S' : Submodule ℂ (GAf L n → W)}
    (hS : ∀ h, ∀ f ∈ S, NG.rt L n h f ∈ S) (h : NG.IsoRep S S') : NG.isoTyp ρ S = NG.isoTyp ρ S' := by sorry
