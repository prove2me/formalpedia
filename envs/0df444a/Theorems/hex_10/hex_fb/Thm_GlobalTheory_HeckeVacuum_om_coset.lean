-- Prove2me | Theorems.hex_10.hex_fb.Thm_GlobalTheory_HeckeVacuum_om_coset
-- name    : GlobalTheory.HeckeVacuum.om_coset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:18:59.447295+00:00
-- url     : https://prove2.me/theorems/10fb97d6-5a05-5f36-aa25-81241d201f89
-- title:
--   Hecke Vacuum: om coset
-- statement:
--   The Hecke Vacuum construction uses the om coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqrtDivMulEqSqrtMul.lean#L252-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqrtDivMulEqSqrtMul.lean#L252-L279

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.HeckeVacuum.om_coset {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} {e : AE D} {P : Pl D.host.E} {ϖ : 𝓞 D.host.E} {k : ℕ}
    {α k₁ k₂ : GA D T} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {f : WO S T → ℂ}
    (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (hL : (ΛT : Set _) = L0c D T)
    (hP : IsIdemAt e P) (hϖ : ϖ ∈ P.asIdeal) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) (hα : IsHeckeElt T e (ϖ : D.host.E) k α)
    (hf : IsThetaFunO ψ S T f) (hv : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f)
    (h₁ : ∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T 1 k₁ u ∈ latO S T ΛS ΛT fun _ => True)
    (h₂ : ∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T 1 k₂ u ∈ latO S T ΛS ΛT fun _ => True)
    (f₁ : om (1, k₁) f = f) (f₂ : om (1, k₂) f = f) :
    (∃ Δ, IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) (k₁ * α * k₂) Δ) ∧
      ∀ Δ, IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) (k₁ * α * k₂) Δ →
        Δ.card = Ideal.absNorm P.asIdeal ^ (k * S.rank) ∧
          om (1, k₁ * α * k₂) f = ((χS (GlobalTheory.VecInv.detAt e hP.1.1 T α) : ℂ) * ((Real.sqrt (Δ.card : ℝ) : ℝ) : ℂ)⁻¹) •
            ∑ u ∈ Δ, heisO ψ S T u f := by sorry
