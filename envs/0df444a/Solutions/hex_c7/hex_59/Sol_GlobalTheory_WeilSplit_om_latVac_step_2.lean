-- Prove2me | solution 2 for GlobalTheory.WeilSplit.om_latVac_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:20:04.385068+00:00
-- url     : https://prove2.me/submissions/6380052c-e29b-4cf2-9fb0-99070c1ab634

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_29.hex_02.Thm_GlobalTheory_WeilSplit_idem_laws
import Theorems.hex_88.hex_db.Thm_GlobalTheory_WeilSplit_om_mul_eig
import Theorems.hex_78.hex_46.Thm_GlobalTheory_WeilSplit_cut_mul_cut
import Theorems.hex_98.hex_90.Thm_GlobalTheory_WeilSplit_mt_cut_sub
import Theorems.hex_a7.hex_fc.Thm_GlobalTheory_WeilSplit_stable_cut
import Theorems.hex_1a.hex_a4.Thm_GlobalTheory_WeilSplit_split_det
import Theorems.hex_34.hex_65.Thm_GlobalTheory_WeilSplit_splitFacO_mul
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_65.hex_96.Thm_GlobalTheory_VecInv_om_latVac_split
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.WeilSplit
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS)
    (hT : IsSelfDualC T ΛT) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hvac : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f) {e e' : AE D} (he : IsSplitIdem D e)
    (a0 : e' * e' = e') (a1 : e * e' = 0) (a2 : e' * cA D e = 0) (a3 : e' * cA D e' = 0)
    (ih : ∀ (g : GA D S) (h : GA D T), SuppAt e' S g → SuppAt e' T h →
      (∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T g h u ∈ latO S T ΛS ΛT fun _ => True) →
      ∀ x y, IsDetAt e' S g x → IsDetAt e' T h y → om (g, h) f = ((splitFacO χS χT x y : Circle) : ℂ) • f)
    {g : GA D S} {h : GA D T} (hg : SuppAt (e + e') S g) (hh : SuppAt (e + e') T h)
    (hL : ∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T g h u ∈ latO S T ΛS ΛT fun _ => True)
    {x y : (AE D)ˣ} (hx : IsDetAt (e + e') S g x) (hy : IsDetAt (e + e') T h y) :
    om (g, h) f = ((splitFacO χS χT x y : Circle) : ℂ) • f := by
  obtain ⟨hb, hc, hb', hc', d2, d3, d4⟩ := idem_laws (cA D) GlobalTheory.DualPairCheck.cA_cA he.1 he.2.1 a0 a1 a2 a3
  have s1 : ∀ (V : HSp D) (g : GA D V), SuppAt e V (cut _ hb hc V g) := fun V g i j => by
    rw [mt_cut_sub, ← mul_assoc, hb]
  have s2 : ∀ (V : HSp D) (g : GA D V), SuppAt (e + e') V g → SuppAt e' V (cut _ hb' hc' V g) := fun V g hg i j => by
    rw [mt_cut_sub]
    exact d4 _ (hg i j)
  have r1 := GlobalTheory.VecInv.om_latVac_split D ψ S T ΛS ΛT χS χT om hW hS hT e he _ _ (s1 S g) (s1 T h)
    (stable_cut hb hc hL) _ _ (GlobalTheory.VecInv.isDetAt_detAt e he.1 S _) (GlobalTheory.VecInv.isDetAt_detAt e he.1 T _) f hf hvac
  have r2 := ih _ _ (s2 S g hg) (s2 T h hh) (stable_cut hb' hc' hL) _ _ (GlobalTheory.VecInv.isDetAt_detAt e' a0 S _)
    (GlobalTheory.VecInv.isDetAt_detAt e' a0 T _)
  have e1 : (g, h) = (cut _ hb hc S g, cut _ hb hc T h) * (cut _ hb' hc' S g, cut _ hb' hc' T h) :=
    Prod.ext (cut_mul_cut hb hc hb' hc' S g).symm (cut_mul_cut hb hc hb' hc' T h).symm
  exact om_mul_eig om e1 r1 r2 ((congrArg₂ (splitFacO χS χT) (split_det hb hc he.1 a0 a1 d2 d3 hb' hc' hx)
    (split_det hb hc he.1 a0 a1 d2 d3 hb' hc' hy)).trans (splitFacO_mul χS χT _ _ _ _))
end GlobalTheory.WeilSplit
