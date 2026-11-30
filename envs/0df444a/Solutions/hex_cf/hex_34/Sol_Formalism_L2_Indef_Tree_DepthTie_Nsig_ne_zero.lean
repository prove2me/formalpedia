-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.Nsig_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:43:27.308636+00:00
-- url     : https://prove2.me/submissions/018e67f7-7679-4992-a180-fc08d4393454

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
  {Dw : ℕ → Datum H} (Xo : ∀ j, Moduli (Dw j) l) (c : Coeff l) [StarRing (𝓞 E)] (Dd : DepData E)
variable {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 c.F) (𝓞 K)] [Algebra (𝓞 E) K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  (O : OnObj S P oc) (ι : Bs.J → ℕ)
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (Q : DepPage) (h : Q.g1.Prime ∧ Q.g2.Prime ∧ Q.q1.Prime ∧ Q.dd.Prime) (DFL DFF : ℕ) :
    Nsig Q DFL DFF ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Nsig Formalism.L2.Pj.DepPage.Z1 Formalism.L2.Pj.DepPage.q
  apply mul_ne_zero
  · exact pow_ne_zero _ (mul_ne_zero h1.ne_zero h2.ne_zero)
  · refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ h3.ne_zero)) (pow_ne_zero _ h4.ne_zero)
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)
end Formalism.L2.Indef.Tree.DepthTie
