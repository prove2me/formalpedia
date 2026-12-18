-- Prove2me | solution 1 for GlobalTheory.RingChain.RingMap.tr_mem_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:00:45.507192+00:00
-- url     : https://prove2.me/submissions/a83d3503-0219-4b13-a912-88cdcf930501

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Definitions.hex_73.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMap
import Theorems.hex_de.hex_1e.Thm_GlobalTheory_RingChain_RingMap_tr_theta
import Theorems.hex_9a.hex_c8.Thm_GlobalTheory_RingChain_RingMap_tr_mem_K
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_8f.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticOffDiagonalBounds_coord
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
variable {D}
namespace GlobalTheory.RingChain.RingMap
theorem _root_.solution (hα : S.Over S' α) (hT : ∀ m, ∃ m', coord D c' m' = tr e e' M α (coord D c m)) (n : ℕ)
    {x : Fin G.height → S.R} (hx : x ∈ H D c n) : tr e e' M (algebraMap S.R S'.R) x ∈ H D c' n := by
  obtain ⟨k, hk, h1⟩ := (mem_H D c n x).1 hx
  exact (mem_H D c' n _).2 ⟨_, tr_mem_K hα hT _ hk, tr_theta hα h1⟩
end GlobalTheory.RingChain.RingMap
