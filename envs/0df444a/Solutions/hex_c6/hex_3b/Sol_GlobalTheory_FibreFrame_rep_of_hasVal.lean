-- Prove2me | solution 1 for GlobalTheory.FibreFrame.rep_of_hasVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:50:43.480779+00:00
-- url     : https://prove2.me/submissions/25058751-251d-4029-8fad-8746679310e0

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_61.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibres
import Theorems.hex_67.hex_62.Thm_GlobalTheory_FibreFrame_fib_snd
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_cf.hex_4c.Thm_GlobalTheory_FibreFrame_Rep_hasVal
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_bf.hex_f6.Thm_GlobalTheory_FibreFrame_le_wchart
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_FibreFrame_rep_comb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibreFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S} (Φ : GenPts A t y) {j : ℕ} [NeZero j]
namespace GlobalTheory.FibreFrame
theorem _root_.solution {n : ℕ} {σ : Fin n → SecP t.PP.L (pullback.fst t.G.hom y) j}
    {s : SecP t.PP.L (pullback.fst t.G.hom y) j} {r : Fin n → ℂ⸨X⸩} {φ : Fin n → A.V → ℂ⸨X⸩}
    (hσ : ∀ i v, HasVal (σ i) (fib (Φ.x v)) (Φ.τ v) (φ i v))
    (hs : ∀ v, HasVal s (fib (Φ.x v)) (Φ.τ v) (∑ i, r i * φ i v)) : Rep (pullback.snd t.G.hom y) σ s r := by
  have h0 := Φ.sep j (comb (pullback.snd t.G.hom y) (Fin.cons (-1) r : Fin (n + 1) → _) (Fin.cons s σ)) fun v => by
    have := (rep_comb (pullback.snd t.G.hom y) (Fin.cons s σ : Fin (n + 1) → _) (Fin.cons (-1) r)).hasVal
      (fib_snd (Φ.x v)) (τ := Φ.τ v) (a := Fin.cons (∑ i, r i * φ i v) fun i => φ i v)
      (Fin.cases (hs v) fun i => hσ i v)
    simpa [Fin.sum_univ_succ] using this
  intro R _ f q k hq hk
  have h1 := rep_comb (pullback.snd t.G.hom y) (Fin.cons s σ : Fin (n + 1) → _) (Fin.cons (-1) r) R f q k hq hk
  have h2 := (congrArg (valR q _) (h0 fun _ => k)).trans
    ((HolHom.valR_eq q _ (le_wchart hk) 0).trans (map_zero _))
  have h3 := h1.symm.trans h2
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_neg, map_one] at h3
  linear_combination -h3
end GlobalTheory.FibreFrame
