-- Prove2me | Theorems.hex_41.hex_73.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_exists_theta
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.exists_theta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:48.114052+00:00
-- url     : https://prove2.me/theorems/41738805-b93f-53a7-b520-0149d65acddf
-- title:
--   Surjection Onto H4: exists theta
-- statement:
--   The Surjection Onto H4 construction uses the exists theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTheta.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTheta.lean#L26-L42

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_95.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemInjectiveExtensionStatement
import Definitions.hex_09.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemScalarTowerExtStatement
import Definitions.hex_ec.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExPStatement
import Definitions.hex_c6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExPOfCompatibleEquivStatement
import Definitions.hex_a6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormsBasisStatement
import Definitions.hex_58.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjectiveStatement
import Definitions.hex_f9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpanStatement
import Definitions.hex_60.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImageStatement
import Definitions.hex_2b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartEmptyBaseChangeStatement
import Definitions.hex_b3.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSingletonBaseChangeStatement
import Definitions.hex_1a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChangeStatement
import Definitions.hex_1a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBaseChangeMapUniqueStatement
import Definitions.hex_45.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChangeStatement
import Definitions.hex_52.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.exists_theta {A : Type} [CommRing A] [Algebra K A] (C : ChartRings K A n d) :
    ∃ (θ : ∀ S, R0 K n d S →ₐ[K] C.R S) (hθ : ∀ S b, θ S (poly n K S b) = toR C S (phi C b)),
      (∀ {S T : Finset (Fin d)} (h : S ⊆ T) y, C.res h (θ S y) = θ T (incl (cone_mono h) y)) ∧
      ∀ S, IsBaseChange (Aa C) (thetaLin C (θ S) (hθ S)) := by sorry
