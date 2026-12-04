-- Prove2me | Theorems.hex_0e.hex_6f.Thm_GlobalTheory_AutPts_mem_iSup_iff
-- name    : GlobalTheory.AutPts.mem_iSup_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:51:54.975049+00:00
-- url     : https://prove2.me/theorems/0e6fef9b-a33e-5c95-84c6-d617fcdfffec
-- title:
--   Aut Pts: mem i Sup iff
-- statement:
--   The Aut Pts construction uses the mem i Sup iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeEigensystemMultiplicities.lean#L35-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeEigensystemMultiplicities.lean#L35-L101

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_5f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffMonicPolySum
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevelStatement
import Definitions.hex_45.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatumStatement
import Definitions.hex_a7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceOutsideNonHyperspecialOfLocalisationStatement
import Definitions.hex_c2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotypicHeckeOperatorHyperspecialActsByScalarStatement
import Definitions.hex_8f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeMultiplicityEqFinrankJointEigenspaceStatement
import Definitions.hex_27.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankJointEigenspaceCoefficientFieldComplexStatement
import Definitions.hex_f6.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigensystemMultiplicities
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutPts

theorem GlobalTheory.AutPts.mem_iSup_iff {V Wf : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Wf] [Module ℂ Wf] {ι : Type}
    [Finite ι] (real : V →ₗ[ℂ] Wf) (hreal : Function.Injective real) (typ : ι → Submodule ℂ V)
    (hind : iSupIndep typ) (htop : ⨆ P, typ P = ⊤) {Par : Type} (Good : Par → Prop) (op : Par → Wf → Wf)
    (hlin : ∀ p, Good p → ∀ (c : ℂ) (f f' : Wf), op p (c • f + f') = c • op p f + op p f')
    (hsc : ∀ P p, Good p → ∃ c : ℂ, ∀ y ∈ typ P, op p (real y) = c • real y) (lam : Par → ℂ) (Q : ι → Prop)
    (hQ : ∀ P, Q P ↔ ∀ p, Good p → ∀ y ∈ typ P, op p (real y) = lam p • real y) (y : V) :
    y ∈ (⨆ P ∈ {P | Q P}, typ P) ↔ ∀ p, Good p → op p (real y) = lam p • real y := by sorry
