-- Prove2me | Theorems.hex_34.hex_ad.Thm_GlobalTheory_CompanionTheory_PotUnr_isdRJ_zero_of_trivial_on_open_inertia
-- name    : GlobalTheory.CompanionTheory.PotUnr.isdRJ_zero_of_trivial_on_open_inertia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:05:27.980624+00:00
-- url     : https://prove2.me/theorems/34ad005b-feb6-55aa-ab89-9116d4401b0b
-- title:
--   Pot Unr: isd RJ zero of trivial on open inertia
-- statement:
--   The Pot Unr construction uses the isd RJ zero of trivial on open inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCharactersDeRhamJumpZero.lean#L205-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCharactersDeRhamJumpZero.lean#L205-L285

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_b6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDataComparison
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZero
import Definitions.hex_f6.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharactersDeRhamJumpZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PotUnr
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.UnramifiedCrys GlobalTheory.Cyc
open scoped Topology
variable {l : ℕ} [Fact l.Prime]
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
set_option maxHeartbeats 3200000
open scoped Classical

theorem GlobalTheory.CompanionTheory.PotUnr.isdRJ_zero_of_trivial_on_open_inertia :
    ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A w →
    ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O),
      GlobalTheory.Pst.Induces Bw →
    ∀ (LL' : FinExt l), Bw.LL.1 ≤ LL'.1 → ∀ (ψ : ↥(Dec (F := E) A) →* (↥LL'.1)ˣ),
      Continuous (fun g => ((ψ g : ↥LL'.1) : Qbar l)) → (∀ g, ‖((ψ g : ↥LL'.1) : Qbar l)‖ = 1) →
      ∀ V : Subgroup (G E Ω), IsOpen (V : Set (G E Ω)) →
      (∀ σ : ↥(Dec (F := E) A), (σ : G E Ω) ∈ V → (σ : G E Ω) ∈ Ine (F := E) A → ψ σ = 1) →
      PositivityTheory.HodgeLocalCharacter.HLC.IsdRJ Bw P LL' ψ 0 := by sorry
