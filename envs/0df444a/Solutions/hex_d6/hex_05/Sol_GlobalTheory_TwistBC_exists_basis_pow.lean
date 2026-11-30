-- Prove2me | solution 1 for GlobalTheory.TwistBC.exists_basis_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:18.356953+00:00
-- url     : https://prove2.me/submissions/f36f9d5f-3e1d-450b-82be-22c209d06a28

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_TwistBC_comb_iff
import Theorems.hex_56.hex_27.Thm_GlobalTheory_TwistBC_exists_tr
import Theorems.hex_11.hex_96.Thm_P2M_GlobalTheory_TwistBC_exists_tr__38ee3c6acb8d
import Theorems.hex_e3.hex_44.Thm_GlobalTheory_TwistBC_Tr_comb_iff
import Theorems.hex_28.hex_5d.Thm_GlobalTheory_TwistBC_trEnd_comp
import Theorems.hex_ee.hex_c4.Thm_GlobalTheory_TwistBC_trEnd_fst
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb gm_div mem_pull LBIso Good val sval FormEq exists_sec exists_gen pullMulSec sval_pullMulSec
  val_pull val_inv exists_chart trF gen_chartPull chartPullId)
open GlobalTheory.AbLaw.SecBC
noncomputable section
open GlobalTheory GlobalTheory.TwistBC
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {T : Over S}
variable {L : LB A.left} {K' : Type} [Fintype K'] {ψ : K' → ((T ⊗ A).left ⟶ A.left)} {ε' : K' → ℤ} {n : ℤ}
  {d : T ⟶ A}
namespace GlobalTheory.TwistBC
theorem _root_.solution (hL : L.IsLB)
    (u : LB.Gen (LB.LinComb L (Sum.elim ψ fun _ : Fin 1 => (trEnd d).left ≫ (snd T A).left)
      (Sum.elim ε' fun _ => -n))) (hu : u.IsGen) {m : ℕ} {b' : Fin m → LB.Sec (LB.LinComb L ψ ε')}
    (hb' : IsSecBasis (LB.LinComb L ψ ε') b') : ∃ b : Fin m → LB.Sec (LPow A L n T), IsSecBasis (LPow A L n T) b := by
  have h₁ := trEnd_comp (mul_inv_cancel d)
  have h₂ := trEnd_comp (inv_mul_cancel d)
  choose b hb using fun i => exists_tr' (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => n) u hL hu h₁ h₂ (b' i)
  refine ⟨b, fun s => ?_⟩
  obtain ⟨s', hs⟩ := exists_tr (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => n) u hL hu s
  refine (existsUnique_congr fun a => ?_).1 (hb' s')
  exact Tr.comb_iff u hL h₁ (a := fun i => (fst T A).left.appTop.hom (a i))
    (fun i => congrArg (fun q => q.appTop.hom (a i)) (trEnd_fst d)) hs hb
end GlobalTheory.TwistBC
