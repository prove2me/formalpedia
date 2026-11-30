-- Prove2me | solution 1 for GlobalTheory.OrbitUnfold.finsum_conjClasses_centralizer_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:41.479827+00:00
-- url     : https://prove2.me/submissions/85c306a3-0c1e-4f5d-866a-e75c4b6751b5

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_88.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitRelFibredEquivariantStatement
import Definitions.hex_fe.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMassStatement
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
import Definitions.hex_1b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumConjClassesCentralizerOrbitsEqPairOrbits
import Theorems.hex_18.hex_cf.Thm_GlobalTheory_OrbitUnfold_conjClassesEquivOrbits_mk
import Theorems.hex_f7.hex_d7.Thm_GlobalTheory_OrbitUnfold_ConjSelf_stabilizer_eq_centralizer
import Theorems.hex_cb.hex_ce.Thm_GlobalTheory_OrbitUnfold_pairTerm_out
import Theorems.hex_14.hex_ba.Thm_GlobalTheory_OrbitUnfold_stabilizer_pair
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_T_finite_support_stabilizerWeightedPairTerm
import Theorems.hex_5e.hex_cb.Thm_GlobalTheory_T_finsum_orbitRel_fibred_equivariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.OrbitUnfold GlobalTheory.OrbitUnfold.ConjSelf
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
namespace GlobalTheory.OrbitUnfold
theorem _root_.solution {Γ Y : Type} [Group Γ] [MulAction Γ Y] (F : Y → Γ → ℂ)
    (hF : ∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ)
    (_hstab : ∀ y : Y, (MulAction.stabilizer Γ y : Set Γ).Finite)
    (hsupp : ∀ y : Y, (Function.support (F y)).Finite)
    (hfin : {o : MulAction.orbitRel.Quotient Γ Y | ∃ γ, F (Quotient.out o) γ ≠ 0}.Finite) :
    ∑ᶠ c : ConjClasses Γ, ∑ᶠ o : MulAction.orbitRel.Quotient (Subgroup.centralizer {Quotient.out c}) Y,
      ((Nat.card (MulAction.stabilizer Γ (Quotient.out o) ⊓ Subgroup.centralizer {Quotient.out c} :
        Subgroup Γ) : ℕ) : ℂ)⁻¹ * F (Quotient.out o) (Quotient.out c) = pairSum F := by
  set e := conjClassesEquivOrbits Γ
  have key := GlobalTheory.T.finsum_orbitRel_fibred_equivariant (H := Γ) (X := Y × ConjSelf Γ) (B := ConjSelf Γ) (E := Y)
    Prod.snd (fun _ _ => rfl) (fun b => Subgroup.centralizer {val b})
    (fun b => by rw [stabilizer_eq_centralizer])
    (fun b y => (y, b)) (fun b y y' h => congrArg Prod.fst h) (fun _ _ => rfl)
    (fun b x hx => ⟨x.1, Prod.ext rfl hx.symm⟩)
    (fun b h hh y => by
      have : h • b = b := by
        rw [← MulAction.mem_stabilizer_iff, stabilizer_eq_centralizer]; exact hh
      show (h • y, b) = (h • y, h • b)
      rw [this])
    (fun q => of (Quotient.out (e.symm q)))
    (fun q => by
      show Quotient.mk _ (of (Quotient.out (e.symm q))) = q
      have hout : ∀ c : ConjClasses Γ, (Quotient.mk (IsConj.setoid Γ) (Quotient.out c) : ConjClasses Γ) = c :=
        fun c => Quotient.out_eq c
      rw [← conjClassesEquivOrbits_mk, hout, Equiv.apply_symm_apply])
    (fun o => pairTerm F (Quotient.out o))
    (GlobalTheory.T.finite_support_stabilizerWeightedPairTerm F hF hsupp hfin)
  unfold pairSum
  rw [key, ← finsum_comp_equiv e]
  refine finsum_congr (fun c => ?_)
  have hc : e.symm (e c) = c := e.symm_apply_apply c
  generalize e.symm (e c) = c' at hc ⊢
  subst hc
  simp only [val_of]
  refine finsum_congr (fun o => ?_)
  rw [pairTerm_out F hF]
  unfold pairTerm
  rw [stabilizer_pair]
  rfl
end GlobalTheory.OrbitUnfold
