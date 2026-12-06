-- Prove2me | solution 1 for GlobalTheory.FlipVertexInv.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:06:53.475208+00:00
-- url     : https://prove2.me/submissions/edd8add7-8416-49a4-8e31-b763f0be9a53

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_6f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensorStatement
import Definitions.hex_94.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedLocalTotalTensorFixedByInnerVertexLevel
import Theorems.hex_97.hex_ce.Thm_GlobalTheory_FlipVertexInv_flips_isAdmissible
import Theorems.hex_fa.hex_2f.Thm_GlobalTheory_FlipVertexInv_mem_flipOrder
import Theorems.hex_0f.hex_d9.Thm_GlobalTheory_FlipVertexInv_mem_inner_opposite
import Theorems.hex_4a.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_open
import Theorems.hex_81.hex_7e.Thm_GlobalTheory_FunObj_GivenAdm_givenStage_isAdmissible
import Theorems.hex_be.hex_cf.Thm_GlobalTheory_FunObj_Good_locGrid_isGood
import Theorems.hex_3c.hex_7b.Thm_GlobalTheory_FunObj_canFlip_flipOrder
import Theorems.hex_4e.hex_ab.Thm_GlobalTheory_FunObj_flipStage_path_level
import Theorems.hex_fe.hex_1f.Thm_GlobalTheory_SplitFlip_Grid_alpha_div_beta
import Theorems.hex_79.hex_2a.Thm_P2M_GlobalTheory_SplitFlip_IsRightTranslationIsometric_cond__7d1c9e0e004a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.FlipVertexInv
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.TopLevelInv
theorem solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T} (S : GridChoice W U) {t : T} (Φ : G.Datum), t ∈ U → ∀ {μ₀ : T}, L.Is μ₀ → (Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q)) → (∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) → ∀ (w : Pl D.host.E), w ∈ locPl G t → ∀ (j : ℕ), j + 1 < D.R.m →
    ∀ (κ : GL (Fin ((locGrid G t w).rank (j + 1, D.R.m))) (Kw w)), κ ∈ givenLevel G t w (j + 1, D.R.m) →
    (locGrid G t w).pathAct .one (oppositePath D.R.m) (Pi.mulSingle (j + 1, D.R.m) κ) (Tflip W S.B t Φ w) =
      Tflip W S.B t Φ w := by
  intro D T L sc G W U S t Φ _ μ₀ hL hde hc w hw j hj κ hκ
  have hg := (Good.locGrid_isGood hL G W t hde hc).1 w hw
  have hm : 0 < D.R.m := by omega
  have h00 := hg.square 0 hm 0 hm
  have hν : ∀ x ∈ flipOrder D.R.m, CondLE (unifAt w) (depthAt G w) ((locGrid G t w).nu x.1 x.2) := by
    intro x hx
    obtain ⟨hi, hj⟩ := mem_flipOrder hx
    rw [← Grid.alpha_div_beta]
    exact (hg.square x.1 hi x.2 hj).condν
  have hfl : (flipStage t w S.B W Φ).IsAdmissible .one (unifAt w) (depthAt G w) :=
    flips_isAdmissible h00.unif h00.cond h00.one_le (flipOrder D.R.m) (givenStage t w S.B Φ) hν (canFlip_flipOrder _).1
      (fun X => GivenAdm.givenLevel_open hL hw X) (GivenAdm.givenStage_isAdmissible hL S.B t Φ hw)
  obtain ⟨hp, hl⟩ := flipStage_path_level t w S.B W Φ
  have := hfl.invariant (j + 1, D.R.m) (hp ▸ mem_inner_opposite hj) κ (hl ▸ hκ)
  rw [hp] at this
  exact this
