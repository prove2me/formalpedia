-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.leafDepthLevel_depth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:33.708231+00:00
-- url     : https://prove2.me/submissions/f24c761c-c277-4309-9d4c-33d87552c1dc

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_d0.hex_3f.Thm_Formalism_L2_Indef_Tree_DepthTie_tieT
import Theorems.hex_ed.hex_55.Thm_Formalism_L2_Indef_Tree_DepthTie_tieE
import Theorems.hex_64.hex_0d.Thm_Formalism_L2_Indef_Tree_DepthTie_nuLevel
import Theorems.hex_44.hex_50.Thm_Formalism_L2_Indef_Tree_DepthTie_sigmaLevel
import Theorems.hex_88.hex_ca.Thm_Formalism_L2_Indef_Tree_DepthTie_nnLevel
import Theorems.hex_32.hex_82.Thm_Formalism_L2_Indef_Tree_DepthTie_page_facts
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3c.hex_5b.Thm_Formalism_L2_Indef_Tree_DepthCond_content_prime_condition_holds
import Theorems.hex_1a.hex_b4.Thm_Formalism_L2_Indef_Tree_DepthCond_leafDepthLevel_of
import Theorems.hex_b5.hex_e2.Thm_Formalism_L2_Indef_Tree_DepthCond_level_condition_holds
import Theorems.hex_2a.hex_c3.Thm_Formalism_L2_Indef_Tree_DepthCond_nu_level_condition_holds
import Theorems.hex_a8.hex_12.Thm_Formalism_L2_Indef_Tree_DepthCond_rounding_condition_holds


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
theorem _root_.solution (N : IndefNum Bs) (Nd : NumDatum)
    (hE : ∀ v j, O.E v j = EAt (Xo := Xo (ι j)) (c := c) (LL := K) Dd v (ι j))
    (hσ : ∀ v j, O.σ v j = sigAt (Dw := Dw (ι j)) (H := H) (LL := K) Dd (ι j))
    (hnn : ∀ j, O.nnK j = nnKAt (H := H) (LL := K) Dd (ι j)) (hT : O.T = ((Dd.Q.T : ℕ) : ℝ))
    (hpr : O.g1 = Dd.Q.g1 ∧ O.g2 = Dd.Q.g2 ∧ O.q1 = Dd.Q.q1 ∧ O.dd = Dd.Q.dd ∧ O.sm = Dd.Q.sm) (hsp : PiSplit (H := H) Dd)
    (hconj : ∀ a : 𝓞 E, star (algebraMap (𝓞 E) K a) = algebraMap (𝓞 E) K (H.bar a))
    (hD : ∀ j, Nd.Dplus (ι j) = (Dd.Dp (ι j) : ℚ) ∧ Nd.Dminus (ι j) = (Dd.Dm (ι j) : ℚ))
    (hPg : LeafPage O) (hTpos : TPos Dd) (tF : ContentEqualsDatumContent N Nd ι) (tP : TiePrimes O Nd) (Dk : Bs.J → ℝ)
    (iD : DegScale O (fun j => (DF (Dw (ι j)) (Dd.aL (ι j)) : ℝ)) Dk) (iP : DegLevelPage O Dk)
    (iR : RamLevel O (e2 c)) : LeafDepthLevel N O := by
  obtain ⟨⟨p1, p2, p3, p4⟩, h12, -⟩ := page_facts Dd O hPg hpr
  exact leafDepthLevel_of N O Nd ι (Dd.Q.T : ℕ) (e1 c) (e2 c) (nuT Xo c Dd ι)
    (fun j => (DF (Dw (ι j)) (Dd.aL (ι j)) : ℝ)) Dk rounding_condition_holds nu_level_condition_holds level_condition_holds
    content_prime_condition_holds hPg (tieT Dd O hT) hTpos (tieE Xo c Dd O ι hE hT hpr) tF tP (nuLevel Xo c Dd O ι hpr) iD iP iR
    (sigmaLevel Dd O ι hσ hnn hsp ⟨p1, p2, p3, p4⟩) (nnLevel Dd O ι hnn hsp ⟨p1, p2⟩ h12 hpr hconj Nd hD)
end Formalism.L2.Indef.Tree.DepthTie
