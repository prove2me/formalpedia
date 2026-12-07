-- Prove2me | Theorems.hex_1f.hex_90.Thm_GlobalTheory_ExtTheta_transport_alt
-- name    : GlobalTheory.ExtTheta.transport_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:54.514561+00:00
-- url     : https://prove2.me/theorems/1f90a5cc-54ff-5ef1-9e97-91b3aaf65b8e
-- title:
--   Ext Theta: transport alt
-- statement:
--   The Ext Theta construction uses the transport alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SplitOutOf.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SplitOutOf.lean#L13-L43

import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenConductor
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_80.hex_ce.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ForcedByAutomorphicSemisimpleData
import Definitions.hex_06.hex_0e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SplitOutOf
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.ExtTheta
variable {D : D7}

theorem GlobalTheory.ExtTheta.transport_alt (U : _root_.GlobalTheory.HeightCounting.AUSideAlt D) (M : MtFam D) {μ₀ μ₁ : D.what₂.Tup} {j₀ j₁ : ℕ} (hμ : μ₀ = μ₁) (hj : j₀ = j₁)
    (a₀ : 1 ≤ j₀) (b₀ : j₀ ≤ D.R.m) (a₁ : 1 ≤ j₁) (b₁ : j₁ ≤ D.R.m) {ι : Type}
    (S₀ : ι → Submodule ℂ (GAf D.host.E D.R.nV → (M μ₀ j₀ a₀ b₀).wt.W))
    (irr₀ : ∀ P, NG.IsIrrRep (M μ₀ j₀ a₀ b₀).wt.ρ (S₀ P))
    (surj : ∀ S', NG.IsIrrRep (M μ₀ j₀ a₀ b₀).wt.ρ S' →
      (NG.isoTyp (M μ₀ j₀ a₀ b₀).wt.ρ S').comap (M μ₀ j₀ a₀ b₀).real ≠ ⊥ → ∃ P, NG.IsoRep (S₀ P) S')
    (S₁ : Submodule ℂ (GAf D.host.E D.R.nV → (M μ₁ j₁ a₁ b₁).wt.W))
    (irr₁ : NG.IsIrrRep (M μ₁ j₁ a₁ b₁).wt.ρ S₁)
    (ne : (NG.isoTyp (M μ₁ j₁ a₁ b₁).wt.ρ S₁).comap (M μ₁ j₁ a₁ b₁).real ≠ ⊥) :
    ∃ P, (∀ (s : SplitPlace D.host.E) (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)) (k : ℕ) (c : ℂ),
      (∀ y ∈ (NG.isoTyp (M μ₁ j₁ a₁ b₁).wt.ρ S₁).comap (M μ₁ j₁ a₁ b₁).real,
        NG.tN (M μ₁ j₁ a₁ b₁).J s ϖ k ((M μ₁ j₁ a₁ b₁).real y) = c • (M μ₁ j₁ a₁ b₁).real y) →
      ∀ y ∈ (NG.isoTyp (M μ₀ j₀ a₀ b₀).wt.ρ (S₀ P)).comap (M μ₀ j₀ a₀ b₀).real,
        NG.tN (M μ₀ j₀ a₀ b₀).J s ϖ k ((M μ₀ j₀ a₀ b₀).real y) = c • (M μ₀ j₀ a₀ b₀).real y) ∧
      (∀ w, D.nbc.locAU j₀ (U.cls j₀ a₀ b₀ { (M μ₀ j₀ a₀ b₀).wt with S := S₀ P, irrS := irr₀ P }) w =
        D.nbc.locAU j₁ (U.cls j₁ a₁ b₁ { (M μ₁ j₁ a₁ b₁).wt with S := S₁, irrS := irr₁ }) w) ∧
      (∀ w, D.nbc.satAU j₀ (U.cls j₀ a₀ b₀ { (M μ₀ j₀ a₀ b₀).wt with S := S₀ P, irrS := irr₀ P }) w =
        D.nbc.satAU j₁ (U.cls j₁ a₁ b₁ { (M μ₁ j₁ a₁ b₁).wt with S := S₁, irrS := irr₁ }) w) ∧
      D.nbc.infW j₀ (D.nbc.wtAU j₀ (U.cls j₀ a₀ b₀ { (M μ₀ j₀ a₀ b₀).wt with S := S₀ P, irrS := irr₀ P })) =
        D.nbc.infW j₁ (D.nbc.wtAU j₁ (U.cls j₁ a₁ b₁ { (M μ₁ j₁ a₁ b₁).wt with S := S₁, irrS := irr₁ })) := by sorry
