-- Prove2me | solution 1 for Formalism.L2.Col.Sc.Fr.stabMapY_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:17.505364+00:00
-- url     : https://prove2.me/submissions/249153b2-761d-48e4-8d9b-2ce7665d891f

import Definitions.hex_94.hex_e6.Def_Formalism_LocalToGlobal_Columns_StabilizerMapTopIndexAltAlt
import Definitions.hex_6d.hex_7e.Def_Formalism_LocalToGlobal_Columns_StabilizerMapTopIndexAlt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col Formalism.L2.Col.Sc Formalism.L2.Col.Sc.Fr
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Col Formalism.L2.Col.Sc
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} (cst : LocCst X (rowSG Pr sel mu)) (L₀ : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (u : Pr.Word) (m2 : ℕ)
  (Λt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Θt : ∀ j, LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG') (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
attribute [local instance] ptYAct
variable (hm : R.m = m2 + 2) (F : TopFr sel mu u hSG)
variable {W cst L₀ u m2 Λt Θt hSG ΛM hm F}
variable (sec : SecY W sel mu cst (L₀.withTop m2 Λt Θt) u m2)
namespace Formalism.L2.Col.Sc.Fr
theorem _root_.solution (hPr : Pr.Ok) (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal) (hL : LevExtL (Λt R.m) hSG ΛM) (hQ : TopLevQ W u Θt hSG ΛM F)
    (c : (ptGSD W ΛM).Cl) : Function.Injective (stabMapY (W := W) (cst := cst) (L₀ := L₀) (m2 := m2) (hm := hm) sec hPr hpi hL hQ c) := by
  intro a b hab
  have h1 := congrArg Subtype.val hab
  have h2 : extYg (W := W) (cst := cst) (L₀ := L₀) (m2 := m2) (hm := hm) hPr hpi hL hQ ((ptGSD W ΛM).outSec.rep c) a.1
        (MulAction.mem_stabilizer_iff.1 a.2) =
      extYg (W := W) (cst := cst) (L₀ := L₀) (m2 := m2) (hm := hm) hPr hpi hL hQ ((ptGSD W ΛM).outSec.rep c) b.1
        (MulAction.mem_stabilizer_iff.1 b.2) :=
    mul_left_cancel (mul_right_cancel h1)
  have h3 : extUH (N_m_succ R) a.1.1 = extUH (N_m_succ R) b.1.1 := congrArg (fun g => g.1) h2
  have h4 : a.1.1 = b.1.1 := rec_extUH_injective (N_m_succ R) h3
  have ha : Deco.act a.1.1.1 a.1.2.1 ((ptGSD W ΛM).outSec.rep c).1 = ((ptGSD W ΛM).outSec.rep c).1 := by
    have h0 := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 a.2)
    exact h0
  have hb : Deco.act b.1.1.1 b.1.2.1 ((ptGSD W ΛM).outSec.rep c).1 = ((ptGSD W ΛM).outSec.rep c).1 := by
    have h0 := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 b.2)
    exact h0
  have hbe : ∀ w : SG', a.1.2.1 w = b.1.2.1 w := by
    intro w
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨y, -, hy⟩ := ((ptGSD W ΛM).outSec.rep c).2.be_surj w (Pi.single i 1)
    have ea : (a.1.2.1 w).1.mulVec (((ptGSD W ΛM).outSec.rep c).1.be w (a.1.1.1.symm (a.1.1.1 y))) =
        ((ptGSD W ΛM).outSec.rep c).1.be w (a.1.1.1 y) :=
      congrFun (congrFun (congrArg Deco.be ha) w) _
    have eb : (b.1.2.1 w).1.mulVec (((ptGSD W ΛM).outSec.rep c).1.be w (b.1.1.1.symm (b.1.1.1 y))) =
        ((ptGSD W ΛM).outSec.rep c).1.be w (b.1.1.1 y) :=
      congrFun (congrFun (congrArg Deco.be hb) w) _
    rw [LinearEquiv.symm_apply_apply] at ea eb
    rw [h4] at ea
    rw [← hy, ea, eb]
  apply Subtype.ext
  apply Prod.ext
  · exact h4
  · apply Subtype.ext
    funext w
    exact hbe w
end Formalism.L2.Col.Sc.Fr
