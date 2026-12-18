-- Prove2me | solution 1 for GlobalTheory.RingChain.RingMap.tr_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:46:06.292814+00:00
-- url     : https://prove2.me/submissions/386816bf-4764-4065-8fb3-f5e73fe3fa0d

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Definitions.hex_73.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMap
import Theorems.hex_ce.hex_09.Thm_GlobalTheory_RingChain_RingMap_piMap_tr
import Theorems.hex_ac.hex_11.Thm_GlobalTheory_RingChain_RingMap_map_zeta_sub_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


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
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingMap
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S S' : CycPerfd p} {h : ℕ}
variable [Algebra S.R S'.R] {α : Ainf p S.R →+* Ainf p S'.R} {G : PDivGroup p S.R} {G' : PDivGroup p S'.R}
  {c : ConstTate (eps S) G} {c' : ConstTate (eps S') G'} {e : G.height = h} {e' : G'.height = h}
  {M : Matrix (Fin h) (Fin h) ℤ}
namespace GlobalTheory.RingChain.RingMap
theorem _root_.solution (hα : S.Over S' α) {n n' : ℕ} {k : Fin G.height → Ainf p S.R} {x : Fin G.height → S.R}
    (hk : (zeta S.ε n - 1) • piMap (fontaineTheta S.R p) _ k = (zeta S.ε n' - 1) • x) :
    (zeta S'.ε n - 1) • piMap (fontaineTheta S'.R p) _ (tr e e' M α k) =
      (zeta S'.ε n' - 1) • tr e e' M (algebraMap S.R S'.R) x := by
  rw [piMap_tr e e' M hα.1, ← map_zeta_sub_one hα, ← map_zeta_sub_one hα, ← (tr e e' M _).map_smulₛₗ,
    ← (tr e e' M _).map_smulₛₗ, hk]
end GlobalTheory.RingChain.RingMap
