-- Prove2me | solution 1 for GlobalTheory.GridJoin.exists_sameWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:36:24.625685+00:00
-- url     : https://prove2.me/submissions/4e49249d-1713-4130-865e-5b74ca8c0174

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Theorems.hex_7e.hex_6c.Thm_GlobalTheory_GridJoin_SameSp_neg
import Theorems.hex_f1.hex_5c.Thm_GlobalTheory_GridJoin_exists_vertices
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_GridJoin_SameSp_ex_mat
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_GridJoin_ex_om
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_GridJoin_ex_vac
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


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
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.GridJoin
theorem _root_.solution {G : GridData L sc} (W : G.Weil) : ∃ (G' : GridData L sc) (W' : G'.Weil), SameWeil W W' ∧
    ∀ X : Node, X.InRange D.R.m → (∀ j, X ≠ .grid 0 j) → (G'.Λ X : Set _) = L0c D (G'.V X) := by
  classical
  obtain ⟨sp, hsp, hL⟩ := exists_vertices G
  let G₁ : GridData L sc := ⟨G.pl, G.ch, sp⟩
  have hN : ∀ X, SameL (G.node X) (G₁.node X) := hsp
  have hS : ∀ p : Pair T, SameSp (G.pS p) (G₁.pS p) := by
    intro p
    cases p with
    | chi i j => exact (hN _).sp.neg
    | mu t i j => exact (hN _).sp
    | core i => exact (hN _).sp.neg
    | top t j => exact (hN _).sp
  have hT : ∀ p : Pair T, SameSp (G.pT p) (G₁.pT p) := by
    intro p
    cases p <;> exact (hN _).sp
  have hcS : ∀ p, G₁.chrS p = G.chrS p := fun p => by
    unfold GridData.chrS
    rw [(hS p).rank]
    rfl
  have hcT : ∀ p, G₁.chrT p = G.chrT p := fun p => by
    unfold GridData.chrT
    rw [(hT p).rank]
    rfl
  choose cart' hcart' using fun X => (hN X).sp.ex_mat (W.cart X)
  choose onb' honb' using fun X => (hN X).sp.ex_mat (W.onb X)
  choose om' hom' hom'' using fun p => ex_om (ψ := W.ψ) (hS p) (hT p) (W.om p)
  choose vac' cos' hvac' hcos1 hcos2 hvis hthe using fun i =>
    ex_vac (ψ := W.ψ) (θ := W.θ) (hN (.grid (i + 1) 0)) (hN (.grid i 0)) G.modul
      (hcart' (.grid (i + 1) 0)) (hcart' (.grid i 0)) (W.vac i) (W.cosVec i)
  let W₁ : G₁.Weil :=
    { ψ := W.ψ, ψ_std := W.ψ_std, θ := W.θ, θ_is := W.θ_is,
      cart := cart', cart_is := fun X hX τ => (hN X).sp.cart (hcart' X) (W.cart_is X hX τ),
      onb := onb', onb_is := fun X hX τ => (hN X).sp.onb (hcart' X) (honb' X) (W.onb_is X hX τ),
      om := om', om_is := fun p hp => by
        rw [hcS p, hcT p]
        exact hom'' p _ _ (W.om_is p hp),
      vac := vac', vac_is := fun i hi => hvis i (W.vac_is i hi),
      cosVec := cos', cosVec_is := by
        obtain ⟨e, he, hc⟩ := W.cosVec_is
        exact ⟨e, he, fun i hi κ => hthe i e (hc i hi) κ⟩ }
  exact ⟨G₁, W₁, {
    pl := rfl, chiH := rfl, chi := rfl, node := hN, ψ := rfl, θ := rfl, cart := hcart', onb := honb',
    om := hom', vac := hvac', cos := fun i => ⟨hcos1 i, hcos2 i⟩ }, hL⟩
end GlobalTheory.GridJoin
