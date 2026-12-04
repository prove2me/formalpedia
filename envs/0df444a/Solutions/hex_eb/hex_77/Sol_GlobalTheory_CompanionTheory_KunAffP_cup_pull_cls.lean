-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunAffP.cup_pull_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:03:58.282615+00:00
-- url     : https://prove2.me/submissions/97479891-ca98-4b2a-a72e-5b8f65e30971

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [Field K] {X X' P : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.KunAffP
theorem _root_.solution (q : X ⟶ Spec (CommRingCat.of K)) (q' : X' ⟶ Spec (CommRingCat.of K)) (p₁ : P ⟶ X) (p₂ : P ⟶ X')
    (w : p₂ ≫ q' = p₁ ≫ q) (V : X.Opens) (V' : X'.Opens) (W : P.Opens)
    (h : ∀ T, inU (p₁ ≫ q) W T → inU q V ((smS p₁ rfl).G.obj T))
    (h' : ∀ T, inU (p₁ ≫ q) W T → inU q' V' ((smS p₂ w).G.obj T))
    {a a' c : ℕ} (hc : a + a' = c) (x : CH.Cn ((inU q V).ι ⋙ G q a) a) (y : CH.Cn ((inU q' V').ι ⋙ G q' a') a') hx hy hz :
    (pairU (p₁ ≫ q) (inU (p₁ ≫ q) W) hc).cup hc ((morV p₁ rfl a h).pull a ((CH.cx _).cls x hx))
      ((morV p₂ w a' h').pull a' ((CH.cx _).cls y hy)) =
    (CH.cx _).cls (cupU (p₁ ≫ q) (inU (p₁ ≫ q) W) hc hc ((morV p₁ rfl a h).pullC a x) ((morV p₂ w a' h').pullC a' y)) hz := by
  have hx₁ : CH.d _ a ((morV p₁ rfl a h).pullC a x) = 0 := by rw [CH.Mor.d_pullC, hx, map_zero]
  have hy₁ : CH.d _ a' ((morV p₂ w a' h').pullC a' y) = 0 := by rw [CH.Mor.d_pullC, hy, map_zero]
  obtain ⟨hz₀, ez⟩ := CrystallineSemistableComparison.P.cup_cls (pairU (p₁ ≫ q) (inU (p₁ ≫ q) W) hc) hc _ _ hx₁ hy₁
  rw [show (morV p₁ rfl a h).pull a ((CH.cx _).cls x hx) = (CH.cx _).cls _ hx₁ from
      CrystallineSemistableComparison.P.mapH_cls (morV p₁ rfl a h).hom a x hx hx₁,
    show (morV p₂ w a' h').pull a' ((CH.cx _).cls y hy) = (CH.cx _).cls _ hy₁ from
      CrystallineSemistableComparison.P.mapH_cls (morV p₂ w a' h').hom a' y hy hy₁, ez]
  rfl
end GlobalTheory.CompanionTheory.KunAffP
