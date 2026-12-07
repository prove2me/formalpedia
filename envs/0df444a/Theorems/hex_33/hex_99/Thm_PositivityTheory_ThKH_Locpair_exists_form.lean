-- Prove2me | Theorems.hex_33.hex_99.Thm_PositivityTheory_ThKH_Locpair_exists_form
-- name    : PositivityTheory.ThKH.Locpair.exists_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:30.548423+00:00
-- url     : https://prove2.me/theorems/3399d65b-5fb2-58e7-bd5a-679e21b57a07
-- title:
--   Locpair: exists form
-- statement:
--   The Locpair construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairRep.lean#L127-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairRep.lean#L127-L163

import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_2b.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoxFunMemSB
import Definitions.hex_fb.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairRep
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_VolHeckeCompare_exists_form
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKH.Locpair.exists_form (Λ : Set ((κ → AF F) × (κ → AF F))) (hΛ : ∀ w ∈ Λ, (1 - atPlace v (1 : Fv F v)) • w ∈ Λ)
    {L : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ} (hL : L ∈ (adeleClass F).adm κ)
    (hi : ∀ w ∈ Λ, ∀ Φ ∈ schA F κ, L (schr ψ w Φ) = L Φ) (h0 : ∃ Φ ∈ schA F κ, L Φ ≠ 0)
    (lv : ((κ → Fv F v) → ℂ) →ₗ[ℂ] ℂ)
    (hv : ∀ w ∈ Λ, ∀ φ ∈ SB _, lv (schr (GlobalTheory.VacAny.psiV ψ v) (locW v w) φ) = lv φ) :
    ∃ l ∈ (adeleClass F).adm κ, (∀ w ∈ Λ, ∀ Φ ∈ schA F κ, l (schr ψ w Φ) = l Φ) ∧
      ∃ (r : (κ → AF F) → ℂ) (c : ℂ), c ≠ 0 ∧ (∀ φ ∈ SB _, Rest (evFin F v) φ r) ∧
        ∀ φ, l (tens (evFin F v) φ r) = c * lv φ := by sorry
