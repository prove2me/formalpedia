-- Prove2me | Theorems.hex_3a.hex_25.Thm_GlobalTheory_GoodLatt_orbit_pow
-- name    : GlobalTheory.GoodLatt.orbit_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:22:55.71936+00:00
-- url     : https://prove2.me/theorems/3a25dfb1-1421-50dd-8635-c7eba8f2de98
-- title:
--   Good Latt: orbit pow
-- statement:
--   The Good Latt construction uses the orbit pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameFieldGoodLatticePotentiallyCrystalline.lean#L20-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameFieldGoodLatticePotentiallyCrystalline.lean#L20-L69

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmegaStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriodsStatement
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_b3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobStableInertiaThrough
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaQlLeInertiaOfFiniteExtensionStatement
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemInerStatement
import Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameFieldGoodLatticePotentiallyCrystalline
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
open GlobalTheory GlobalTheory.GoodLatt

theorem GlobalTheory.GoodLatt.orbit_pow {G LL : Type} [Group G] [Field LL] (I : Subgroup G) (F : G) (P : G → Prop) (l : ℕ)
    (hI : ∀ g ∈ I, F⁻¹ * g * F ∈ I)
    (Sig : Finset (I →* LLˣ)) (hFS : FrobStable I F Sig)
    (hR : ∀ χ ∈ Sig, ∀ g h : I, P h → (g : G) = F⁻¹ * h * F → χ h = χ g ^ l)
    (χ : I →* LLˣ) (hχ : χ ∈ Sig) :
    (∀ n : ℕ, ∃ b ∈ Sig, ∀ g : I, P g → b g ^ (l ^ n) = χ g) ∧
      ∃ k, 1 ≤ k ∧ k ≤ Sig.card ∧ ∀ g : I, P g → χ g ^ (l ^ k) = χ g := by sorry
