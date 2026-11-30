-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.LineUnit.hf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:02:10.216127+00:00
-- url     : https://prove2.me/submissions/156fa20a-2b10-40f3-b2af-0e2a06d2a323

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_5b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonTwo
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.LineUnit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.Top.LineUnit
theorem _root_.solution {Y : Model Xo c β} {S : Finset ℕ} {M : RootModel (CMType H) (D.p + D.q)}
    {Sys : PB.AnSys (dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
    (o : RootOrigin Y S M Fx) {z : (Σ k, M.ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal M.y)) {r : ℂ} (hr : r ≠ 0) :
    Fx.hf (fun i => r * z ⟨o.k₀, o.ix i⟩) = ‖r‖ * Fx.hf fun i => z ⟨o.k₀, o.ix i⟩ := by
  classical
  let cc : M.K → ℂ := fun k => if k = o.k₀ then r else 1
  have hcc : ∀ k, cc k ≠ 0 := fun k => by
    by_cases e : k = o.k₀ <;> simp [cc, e, hr]
  have hz' := mcPts_smul M.arith.2.1.2.1 cc hcc hz
  have e1 := o.A_h _ hz'
  have e2 := M.A.smul cc z hcc
  have e3 := o.A_h _ hz
  have e4 : (∏ k, ‖cc k‖ ^ M.A.a k) = ‖r‖ := by
    rw [Finset.prod_eq_single o.k₀]
    · simp [cc, o.A_deg.1]
    · intro k _ hk
      simp [o.A_deg.2 k hk]
    · simp
  have e5 : cc o.k₀ = r := by simp [cc]
  rw [e4, e3] at e2
  rw [← e2, e1]
  simp only [e5]
end GlobalTheory.CompanionTheory.Ar.Top.LineUnit
