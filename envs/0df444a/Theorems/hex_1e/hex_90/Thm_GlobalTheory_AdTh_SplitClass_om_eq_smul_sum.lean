-- Prove2me | Theorems.hex_1e.hex_90.Thm_GlobalTheory_AdTh_SplitClass_om_eq_smul_sum
-- name    : GlobalTheory.AdTh.SplitClass.om_eq_smul_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:32:27.486931+00:00
-- url     : https://prove2.me/theorems/1e90449a-d4af-535c-8e4e-fd85c8723183
-- title:
--   Split Class: om eq smul sum
-- statement:
--   The Split Class construction uses the om eq smul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumSplitPlaceReadsThetaClassically.lean#L108-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumSplitPlaceReadsThetaClassically.lean#L108-L200

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_d3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxTranslateExponent
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
set_option maxHeartbeats 800000

theorem GlobalTheory.AdTh.SplitClass.om_eq_smul_sum {θ : InfFam D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) (hθ : IsInfFam θ)
    (hS : S.SigOK) (hT : T.SigOK) {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} (hsS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ))
    (hsT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ))
    {ΛS ΛS' : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hΛS : IsSelfDualC S ΛS) (hΛS' : IsSelfDualC S ΛS') (hΛT : IsSelfDualC T ΛT) {e : AE D} (he : IsSplitIdem D e)
    {h : GA D S} (hh : SuppAt e S h) {y : (AE D)ˣ} (hy : IsDetAt e S h y) {Λ Λ' : AddSubgroup (WO S T)}
    (hΛ : Λ = latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    (hΛ' : Λ' = latO S T (ΛS' : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    (hmove : ∀ u : WO S T, u ∈ Λ' ↔ ∃ u₀ ∈ Λ, u = actO S T h 1 u₀) {f : WO S T → ℂ}
    (hf : IsVacO ψ θ S T sS sT ΛS ΛT f) {ι : Type} (s : Finset ι) (a : ι → WO S T) (c : ι → ℂ)
    (ha : ∀ i ∈ s, a i ∈ Λ') (hc : ∀ i ∈ s, ‖c i‖ = 1) (hex : ∀ u ∈ Λ', ∃ i ∈ s, u - a i ∈ Λ)
    (hun : ∀ i ∈ s, ∀ j ∈ s, a i - a j ∈ Λ → i = j)
    (hsg : ∀ F, IsThetaFunO ψ S T F → IsLatVac (heisO ψ S T) Λ' F → ∀ i ∈ s, c i • heisO ψ S T (a i) F = F)
    (hG : IsLatVac (heisO ψ S T) Λ' (∑ i ∈ s, c i • heisO ψ S T (a i) f)) :
    om (h, 1) f = (((χT y : Circle) : ℂ)⁻¹ * ((Real.sqrt (s.card : ℝ) : ℝ) : ℂ)⁻¹) •
      ∑ i ∈ s, c i • heisO ψ S T (a i) f := by sorry
