-- Prove2me | Theorems.hex_03.hex_f2.Thm_GlobalTheory_GoodLatt_chars_main
-- name    : GlobalTheory.GoodLatt.chars_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:22:48.912804+00:00
-- url     : https://prove2.me/theorems/03f2a588-f32e-5cb1-b2ca-57fed60cddf5
-- title:
--   Good Latt: chars main
-- statement:
--   The Good Latt construction uses the chars main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameFieldGoodLatticePotentiallyCrystalline.lean#L113-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameFieldGoodLatticePotentiallyCrystalline.lean#L113-L294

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

theorem GlobalTheory.GoodLatt.chars_main {G LL : Type} [Group G] [Field LL] (I IK H : Subgroup G) (W : G → LL → Prop)
    (l a e N : ℕ) [NeZero e] (Fr : G) (Sig : Finset (I →* LLˣ))
    (ha1 : 1 ≤ a) (hka : ∀ k, 1 ≤ k → k ≤ N → k ∣ a) (he1 : e + 1 = l ^ a)
    (hIK : IK ≤ I) (hHn : H.Normal) (hI : ∀ (F g : G), g ∈ I → F⁻¹ * g * F ∈ I)
    (hIKc : ∀ (τ g : G), g ∈ IK → τ⁻¹ * g * τ ∈ IK)
    (hdec : ∀ g ∈ I, ∃ s ∈ IK, s⁻¹ * g ∈ H)
    (hFS : FrobStable I Fr Sig) (h1 : 1 ∈ Sig) (hcard : Sig.card ≤ N)
    (hH : ∀ χ ∈ Sig, ∀ g : I, (g : G) ∈ H → χ g = 1)
    (hR : ∀ χ ∈ Sig, ∀ g h : I, (h : G) ∈ IK → (g : G) = Fr⁻¹ * h * Fr → χ h = χ g ^ l)
    (hw1 : ∀ g ∈ IK, ∃ w, W g w ∧ w ^ e = 1)
    (g0 : G) (hg0 : g0 ∈ IK) (w0 : LL) (hw0 : W g0 w0) (hprim : IsPrimitiveRoot w0 e)
    (hcx : ∀ χ ∈ Sig, (∀ g : I, (g : G) ∈ IK → χ g ^ e = 1) →
      ∃ c : ZMod e, ∀ g : I, (g : G) ∈ IK → ∀ w, W g w → ((χ g : LLˣ) : LL) = w ^ c.val) :
    ∃ Sig' : Finset (ZMod e), (∀ c ∈ Sig', (l : ZMod e) * c ∈ Sig') ∧ (0 : ZMod e) ∈ Sig' ∧
      Sig'.card ≤ N ∧ maxPeriod l Sig' = Formalism.MainNotions.ElementDenominator.rPrime I Fr Sig ∧
      ∀ χ ∈ Sig, ∃ c ∈ Sig', ∀ g : I, (g : G) ∈ IK → ∀ w, W g w → ((χ g : LLˣ) : LL) = w ^ c.val := by sorry
