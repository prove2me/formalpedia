-- Prove2me | solution 1 for GlobalTheory.Grid.stepVec_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:47:00.991489+00:00
-- url     : https://prove2.me/submissions/ce326994-5cd6-4dd4-bd31-e8d1a1bab90f

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpMulZero
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicRightTranslateFinite
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
import Definitions.hex_f2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsAreGridArrows
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f4.hex_18.Thm_GlobalTheory_Chain_StepVac_placeModel_span_ne
import Theorems.hex_af.hex_18.Thm_GlobalTheory_PlaceDatum_exists_den_frMapO
import Theorems.hex_5d.hex_f2.Thm_GlobalTheory_PlaceDatum_exists_nsmul_of_frMapO
import Theorems.hex_79.hex_39.Thm_GlobalTheory_PlaceDatum_frMapO_add
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_PlaceDatum_infPart_idemSum
import Theorems.hex_04.hex_d2.Thm_GlobalTheory_PlaceDatum_infPart_of_half
import Theorems.hex_46.hex_f9.Thm_GlobalTheory_PlaceDatum_isSBHalf_of_red
import Theorems.hex_bb.hex_24.Thm_GlobalTheory_PlaceDatum_omegaG_congr
import Theorems.hex_6b.hex_d3.Thm_GlobalTheory_PlaceDatum_omegaQ_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
namespace GlobalTheory.Grid
theorem _root_.solution
    {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    {βS : GL (Fin S.rank) (Datum.EAf D)} {βT : GL (Fin T.rank) (Datum.EAf D)} {L : LevDat D.host.E ℂ S.rank}
    {χ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {Q : Finset (Pl D.host.E)}
    {ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {f₀ f : WO S T → ℂ} (dS : IsSelfDualC S ΛS) (dT : IsSelfDualC T ΛT)
    (h : IsStepVecOf ψ θ S T sS sT ΛS ΛT βS βT L χ Q ξ f₀ f) :
    f ∈ Submodule.span ℂ (Set.range fun a : {a : WO S T // a.map (infPart D) = 0} => heisO ψ S T a f₀) := by
  classical
  obtain ⟨hv, e, he', ⟨Tm, hTm⟩, hall⟩ := h
  obtain ⟨P, he, hP⟩ : ∃ P, IsIdemSum e P ∧ ∀ PP, PP ∈ P ↔ PP ∈ L.Pg ∨ PP ∈ Q :=
    ⟨_, he', fun PP => Finset.mem_union⟩
  have hinf := GlobalTheory.PlaceDatum.infPart_idemSum he
  obtain ⟨K, hK, hC⟩ := GlobalTheory.PlaceDatum.exists_nsmul_of_frMapO dS.1 dT.1 βS βT
  have hSB := GlobalTheory.PlaceDatum.isSBHalf_of_red e _ (frMapO S T βS βT) (GlobalTheory.PlaceDatum.frMapO_add βS βT)
      (GlobalTheory.PlaceDatum.exists_den_frMapO dS.1.fg dT.1.fg βS βT)
      ⟨K, hK, fun t ht => hC t (GlobalTheory.PlaceDatum.infPart_of_half hinf ht)⟩ P
      (fun y => omegaG L χ y * omegaQ Q L.r ξ 1 y) fun y y' h => by
        rw [GlobalTheory.PlaceDatum.omegaG_congr _ _ y y' fun PP hPP => h PP ((hP PP).2 (Or.inl hPP)),
          GlobalTheory.PlaceDatum.omegaQ_congr _ _ _ 1 y y' fun PP hPP => h PP ((hP PP).2 (Or.inr hPP))]
  rw [hall Tm hTm]
  exact (GlobalTheory.Chain.StepVac.placeModel_span_ne hv.1 dS dT (GlobalTheory.PlaceDatum.idemSum_mul_self he) he.2 hinf hTm hSB).1
end GlobalTheory.Grid
