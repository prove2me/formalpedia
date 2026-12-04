-- Prove2me | Theorems.hex_47.hex_74.Thm_GlobalTheory_CoverModel_bridge
-- name    : GlobalTheory.CoverModel.bridge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:08:26.102481+00:00
-- url     : https://prove2.me/theorems/47745c8e-e91f-502e-b707-40cc337c0ca0
-- title:
--   Cover Model: bridge
-- statement:
--   The Cover Model construction uses the bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModelsAreCoverSeries.lean#L502-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModelsAreCoverSeries.lean#L502-L540

import Mathlib
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Matrix MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters GlobalTheory.RealPar GlobalTheory.ConjDS GlobalTheory.CoverDS GlobalTheory.Chain.RealIt.LocalFromCover
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoverModel
variable {p q n : ℕ}
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.CoverModel.bridge (hD : GlobalTheory.Published.DiscreteSeriesCover) (hH : GlobalTheory.Published.HarishChandraModules) (X : ProvA)
    (M : DSModel V S) (τ : D.what₂.Tau) {l₁ l₂ : List ℚ} {c : ℚ} (hS : HidaSetting X p q l₁ l₂ c S τ)
    {s : ℂ →+* ℂ} [RingHomInvPair s s] (hs : ∀ r : ℝ, s r = r) (ψ : Mat p q → Mat p q)
    (hψ : ∀ e, SignCompat (M.ε τ) e → IsFormIso (M.ε τ) fun g => plainMat e (ψ g))
    {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {σ' : Matrix (Fin V.rank) (Fin V.rank) ℂ → (H' →L[ℂ] H')} (hσ' : IsDS (fun a => M.ε τ a.rev) (nr (M.lam τ)) σ')
    (C : M.H τ ≃ₛₗᵢ[s] H') (hC : ∀ (e : Ix p q ≃ Fin V.rank) g x,
      σ' (plainMat e g) (C x) = C (M.σ τ (plainMat (e.trans Fin.revPerm) (ψ g)) x)) :
    (∃ e : Ix p q ≃ Fin V.rank, SignCompat (M.ε τ) e) ∧
    ∃ m : ℤ, (m : ℚ) = 2 * c ∧ ∀ e : Ix p q ≃ Fin V.rank, SignCompat (M.ε τ) e →
      ∃ U : M.H τ ≃ₛₗᵢ[s] (X.ds p q (ofBlocks l₁ l₂)).U.H,
        Matches (X.ds p q (ofBlocks l₁ l₂)) M τ (fun g => plainMat e (ψ g)) m U := by sorry
