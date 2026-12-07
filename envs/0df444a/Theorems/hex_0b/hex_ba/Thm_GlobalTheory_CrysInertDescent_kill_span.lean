-- Prove2me | Theorems.hex_0b.hex_ba.Thm_GlobalTheory_CrysInertDescent_kill_span
-- name    : GlobalTheory.CrysInertDescent.kill_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:19.786679+00:00
-- url     : https://prove2.me/theorems/0bba65db-6abd-5ca6-85cc-6af86e54f7af
-- title:
--   Crys Inert Descent: kill span
-- statement:
--   The Crys Inert Descent construction uses the kill span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineOfInertiaTrivialOnCrystallinePeriods.lean#L183-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineOfInertiaTrivialOnCrystallinePeriods.lean#L183-L198

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_f4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixesMaximalUnramifiedExtensionQlStatement
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodsExtensionSpanStatement
import Definitions.hex_e6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertiaMulGaloisCompositumStatement
import Definitions.hex_e5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpeiserDescentSpanStatement
import Definitions.hex_9f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfCrystallinePeriodsLeSpanStatement
import Definitions.hex_ac.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriods
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CrysInertDescent.kill_span (P : LocPrime l) {LL : FinExt l} (T : QLat LL) (K K'' : FinExt l)
    (Φ : Module.End ↥LL.1 (T.V ⊗[ℚ_[l]] P.R.B))
    (hcm : ∀ c : ↥(K0 K''), Commute (mulVB (K₀ := ↥(K0 K'')) (B := P.R.B) (V := T.V) (LL := ↥LL.1) c) Φ)
    (hp : ∀ x ∈ Dcris (P.PD K) (T.ρ.comp (inclG K)), Φ x = 0) :
    ∀ w ∈ Submodule.span ↥(K0 K'') (↑(DcrisK₀ (P.PD K) (T.ρ.comp (inclG K))) : Set (P.R.B ⊗[ℚ_[l]] T.V)),
      Φ (TensorProduct.comm ℚ_[l] P.R.B T.V w) = 0 := by sorry
