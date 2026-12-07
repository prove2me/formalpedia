-- Prove2me | solution 1 for GlobalTheory.RatInv.cover_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:41:17.734642+00:00
-- url     : https://prove2.me/submissions/81844775-4143-4a91-b297-675db3a37333

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_17.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumUniquenessOnSimplyConnectedStatement
import Definitions.hex_70.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTwistByCharacterStatement
import Definitions.hex_37.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIndexPreservedByActionStatement
import Definitions.hex_50.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTransformUnderSymplecticStatement
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumTransformUnderUnipotentStatement
import Definitions.hex_eb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneChainDescentFirst
import Theorems.hex_5a.hex_ea.Thm_GlobalTheory_RatInv_riem_int
import Theorems.hex_b6.hex_20.Thm_GlobalTheory_T_datum_twist_by_character
import Theorems.hex_76.hex_f9.Thm_GlobalTheory_T_flat_datum_uniqueness_on_simply_connected
import Theorems.hex_a7.hex_68.Thm_GlobalTheory_finite_quotient_of_isLat_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatInv
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.RatInv
theorem _root_.solution (hN : Naturality) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hB : SimplyConnectedSpace B) {j : Fl g → Pt E g → ℂ} {m : Pt E g → ℝ}
    (hd : IsDatum B τ (stdLat g) j m) (hc : ChernIsFlat B τ m) {M : Submodule ℤ (Fl g)}
    (hM : IsLat M) (hle : M ≤ stdLat g) (β : Fin n → E) {b : E} (hb : b ∈ B) {T : Ext (n + n)}
    (hT : IsTorsionForm τ (stdLat g) j m β b T) :
    IsTorsionForm τ M j m β b (Nat.card (stdLat g ⧸ M.submoduleOf (stdLat g)) • T) := by
  have hfin : Finite (stdLat g ⧸ M.submoduleOf (stdLat g)) :=
    GlobalTheory.finite_quotient_of_isLat_le M (stdLat g) hM hd.2.1 hle
  have hall : ∀ χ : AddChar (stdLat g ⧸ M.submoduleOf (stdLat g)) ℂ,
      IsTorsionForm τ (stdLat g) (twistFactor M (stdLat g) χ j) m β b T := fun χ =>
    GlobalTheory.T.flat_datum_uniqueness_on_simply_connected hN.2.2.1 hN.2.2.2.1 E g n B τ hB (stdLat g) (riem_int le_rfl) j _ m m hd hc
      (GlobalTheory.T.datum_twist_by_character E g B τ M (stdLat g) j m hd hM hle χ) hc β b hb T hT
  have h := hN.2.2.2.2.2.1 E g n B τ M (stdLat g) j m hd hM hle β b hb (fun _ => T) hall
  have e : ∑ᶠ _ : AddChar (stdLat g ⧸ M.submoduleOf (stdLat g)) ℂ, T =
      Nat.card (stdLat g ⧸ M.submoduleOf (stdLat g)) • T := by
    have := Fintype.ofFinite (stdLat g ⧸ M.submoduleOf (stdLat g))
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, AddChar.card_eq,
      Nat.card_eq_fintype_card]
  rwa [e] at h
end GlobalTheory.RatInv
