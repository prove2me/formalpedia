-- Prove2me | solution 1 for LateralTheory.E.GenPf.ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:28.212019+00:00
-- url     : https://prove2.me/submissions/28a42440-ffb0-4ac6-80dc-5e10ed9619d9

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_16.hex_7c.Thm_LateralTheory_E_GenPf_ring_ann
import Theorems.hex_e3.hex_33.Thm_LateralTheory_E_MulPf_sec_single
import Theorems.hex_af.hex_f8.Thm_LateralTheory_E_MulPf_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution {q : ℕ} (j l : ℤ) {X : Scheme.{0}} (ζ : Prim q Γ(X, ⊤)) (c : ULift.{1} (ZMod q))
    (h : c • twGen j ζ = 0) : c • twGen l ζ = 0 := by
  have h0 : ofRings.sec (twF q j) X (Submodule.Quotient.mk (Finsupp.single ζ c) : (twF q j).obj Γ(X, ⊤)) =
      ofRings.sec (twF q j) X 0 := by
    rw [sec_single, h]
    exact (map_zero _).symm
  have hS := Presheaf.equalizerSieve_mem Scheme.etaleTopology (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q j))
    (X := op X) _ _ h0
  refine sep _ hS _ _ (fun Y f hf => ?_)
  have hf' : (Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map f.appTop.hom) (Finsupp.single ζ c)) :
      (twF q j).obj Γ(Y, ⊤)) = 0 := Eq.trans hf (map_zero _)
  rw [Finsupp.mapDomain_single] at hf'
  by_cases hY : Nonempty Y
  · haveI : Nontrivial Γ(Y, ⊤) := by
      haveI : Nonempty (⊤ : Y.Opens) := hY.elim fun y => ⟨⟨y, trivial⟩⟩
      infer_instance
    have hc := ring_ann j _ c ((Submodule.Quotient.mk_eq_zero _).1 hf')
    rw [hc, zero_smul]
  · haveI : IsEmpty Y := not_nonempty_iff.1 hY
    exact sep ⊥ (by exact Scheme.bot_mem_grothendieckTopology Y) _ _ (fun _ _ hg => hg.elim)
end LateralTheory.E.GenPf
