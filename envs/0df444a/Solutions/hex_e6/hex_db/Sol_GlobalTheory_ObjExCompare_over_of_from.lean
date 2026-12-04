-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.over_of_from
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:39.576265+00:00
-- url     : https://prove2.me/submissions/dafc9151-4145-4927-878b-ac0fcb8e2cb8

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {C : FC} {s : Scale} {H : Host R} (hK : H.ccK = ⊤)
    (a b : ℕ → ℤ) {M : ℕ} (c : Fin M → Fin (R.k - 2) → Bool) (hc : Function.Injective c)
    {off : ℕ → ℕ → ℝ} {u0 : R.A} {p : Pt C} (hs : p.L.sc = s)
    (hF : p.From H (fun t => a t.val) (fun t => b t.val) c u0.val) (hB : BsCanon p)
    (hoff : ∀ (j : ℕ) (t : G.HH p.D), p.ta.Gx.off j (false, t) = off j t.val)
    (S : Finset ℕ) (hS : ∀ l, l ∈ S ↔ ∃ u, (p.D.mem u).A.T = l) (hcp : ∀ l ∈ S, Nat.Coprime l H.QS)
    (hh : (⟨p.D.R, p.D.host⟩ : Σ R' : Ranks, Host R') = ⟨R, hostAt H hK u0 S hcp⟩) :
    ∃ T : codeOf c hc → ℕ, Over p s H hK Arith.bsH a b (codeOf c hc) off u0 T := by
  obtain ⟨hR, -, -, -, -, -, -, -, -, -, -, hw, ⟨eW, he⟩, -⟩ := hF
  subst hR
  set e := eW.trans (codeEquiv c hc) with hedef
  refine ⟨fun w => (p.D.mem (e.symm w)).A.T, ?_, hs, fun h t h' t' e1 e2 => ?_, hoff, fun t => hw t _ rfl, e, fun u l => ?_,
    fun u => congrArg (fun v => (p.D.mem v).A.T) (e.symm_apply_apply u).symm⟩
  · have : S = Finset.univ.image (fun w => (p.D.mem (e.symm w)).A.T) := by
      ext l
      rw [hS, Finset.mem_image]
      exact ⟨fun ⟨u, hu⟩ => ⟨e u, Finset.mem_univ _, by rw [e.symm_apply_apply, hu]⟩, fun ⟨w, _, hw⟩ => ⟨_, hw⟩⟩
    rw [← this]
    exact ⟨hcp, hh⟩
  · rw [hB, Formalism.HC.Frame.A.val_injective _ e1, Formalism.HC.Frame.A.val_injective _ e2]
  · rw [he u l.1, dif_pos l.2]
    rfl
end GlobalTheory.ObjExCompare
