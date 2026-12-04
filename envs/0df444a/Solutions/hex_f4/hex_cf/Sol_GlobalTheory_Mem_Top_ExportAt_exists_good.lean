-- Prove2me | solution 1 for GlobalTheory.Mem.Top.ExportAt.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:44:15.195687+00:00
-- url     : https://prove2.me/submissions/d4e1010d-4b9d-4ee4-9793-ba5a4a20020a

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_6a.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EtaJUntw
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1b.hex_02.Thm_Formalism_MainNotions_twEps_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable {D : D7}
open Classical
namespace GlobalTheory.Mem.Top
namespace ExportAt
theorem _root_.solution {nch : NChoice D} {xd : ThData D} (h : ExportAt D nch xd)
    (hW : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → D.ntw.NonzeroIndexPlace (nch.twI w)) (A : D.ntw.Tw → Finset (PlE D.host)) :
    ∃ (N0 : D.ntw.Tw → ℕ) (S : ∀ (i : D.ntw.Tw) (j : ℕ) (b : Bool), Finset (D.nexp.Dat i j b))
      (Q : D.ntw.Tw → Finset (PlE D.host)) (k : D.ntw.Tw → ℕ) (ψ : ∀ i, D.ntw.RCG i (Q i) →* (D.ntw.Ok i (k i))ˣ),
      ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → TwIn.Ok (⟨twEOf xd, N0, S⟩ : TwIn D) (nch.twI w) ∧
        ∀ a : ℤ, IsCoprime a (D.ntw.l (nch.twI w) : ℤ) →
          IntegralHeckeForms.GoodTw D.nexp (BlochKatoReduction.bk0 D) (twEOf xd) N0 (nch.twI w) (twEps D (nch.twI w)) (S (nch.twI w)) (A (nch.twI w))
            (Q (nch.twI w)) (k (nch.twI w)) (ψ (nch.twI w) ^ a) := by
  obtain ⟨N0, S, hp, hs⟩ := h
  have key : ∀ i : D.ntw.Tw, ∃ (Q : Finset (PlE D.host)) (k : ℕ) (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ),
      (D.ntw.NonzeroIndexPlace i ∧ BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) i ∧ TwIn.Ok (⟨twEOf xd, N0, S⟩ : TwIn D) i) →
      ∀ a : ℤ, IsCoprime a (D.ntw.l i : ℤ) →
        IntegralHeckeForms.GoodTw D.nexp (BlochKatoReduction.bk0 D) (twEOf xd) N0 i (twEps D i) (S i) (A i) Q k (ψ ^ a) := by
    intro i
    by_cases hi : D.ntw.NonzeroIndexPlace i ∧ BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) i ∧ TwIn.Ok (⟨twEOf xd, N0, S⟩ : TwIn D) i
    · obtain ⟨Q, k, ψ, hG⟩ := hp i hi.1 hi.2.1 _ (twEps_pos D i) hi.2.2.1 _ hi.2.2.2 (A i)
      exact ⟨Q, k, ψ, fun _ => hG⟩
    · exact ⟨∅, 0, 1, fun h => absurd h hi⟩
  choose Q k ψ hG using key
  exact ⟨N0, S, Q, k, ψ, fun w hw => ⟨(hs w hw).2, hG _ ⟨hW w hw, hs w hw⟩⟩⟩
end ExportAt
end GlobalTheory.Mem.Top
