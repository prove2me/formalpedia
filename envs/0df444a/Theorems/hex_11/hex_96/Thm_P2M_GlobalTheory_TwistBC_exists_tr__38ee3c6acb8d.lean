-- Prove2me | Theorems.hex_11.hex_96.Thm_P2M_GlobalTheory_TwistBC_exists_tr__38ee3c6acb8d
-- name    : P2M_GlobalTheory_TwistBC_exists_tr__38ee3c6acb8d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:51:13.927566+00:00
-- url     : https://prove2.me/theorems/11967737-f9bb-42e6-a823-4c3d57d2262f
-- title:
--   P2 M Global Theory Twist BC exists tr  38ee3c6acb8d: P2 M Global Theory Twist BC exists tr  38ee3c6acb8d
-- statement:
--   The P2 M Global Theory Twist BC exists tr  38ee3c6acb8d construction uses the P2 M Global Theory Twist BC exists tr  38ee3c6acb8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SectionsPowerTwistBasisStableBaseChange.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SectionsPowerTwistBasisStableBaseChange.lean#L102-L111

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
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
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
variable {ψ : K' → (Y ⟶ X)} {ε' : K' → ℤ} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {τ σ : Y ⟶ Y}
  (u : LB.Gen (LB.LinComb L (Sum.elim ψ fun k => τ ≫ φ k) (Sum.elim ε' fun k => -ε k)))

theorem P2M_GlobalTheory_TwistBC_exists_tr__38ee3c6acb8d (hL : L.IsLB) (hu : u.IsGen) (h₁ : σ ≫ τ = 𝟙 Y) (h₂ : τ ≫ σ = 𝟙 Y)
    (s' : LB.Sec (LB.LinComb L ψ ε')) : ∃ s, Tr u s' s := by sorry

alias «GlobalTheory».«TwistBC».«exists_tr'» := P2M_GlobalTheory_TwistBC_exists_tr__38ee3c6acb8d
