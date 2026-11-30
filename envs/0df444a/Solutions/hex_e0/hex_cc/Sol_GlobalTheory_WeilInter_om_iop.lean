-- Prove2me | solution 1 for GlobalTheory.WeilInter.om_iop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:24.08469+00:00
-- url     : https://prove2.me/submissions/6166f986-4f90-43e2-9440-7cdb3454274d

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_e9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLatticesFormSelfDualTriples
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsThetaLatticeCorrespondenceWeilOperatorStatement
import Definitions.hex_e4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationThetaMovedLatticeStatement
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosureStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwiner
import Theorems.hex_63.hex_25.Thm_GlobalTheory_WeilInter_sd_of_moves
import Theorems.hex_ab.hex_bf.Thm_GlobalTheory_WeilInter_klat
import Theorems.hex_b3.hex_ad.Thm_GlobalTheory_WeilInter_quot_bijective
import Theorems.hex_8c.hex_52.Thm_GlobalTheory_WeilInter_wd_congr
import Theorems.hex_fb.hex_ad.Thm_GlobalTheory_WeilInter_iop_sum
import Theorems.hex_2c.hex_bb.Thm_GlobalTheory_WeilInter_om_sum
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_eb.hex_5c.Thm_GlobalTheory_NormSum_exists_pt_of_mem_La_moved
import Theorems.hex_a5.hex_28.Thm_GlobalTheory_T_exists_thetaLattice_correspondence_weilOperator
import Theorems.hex_a6.hex_0a.Thm_GlobalTheory_T_thetaFunctions_all_levels_closure
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_T_weilRepresentation_theta_moved_lattice
import Theorems.hex_67.hex_a2.Thm_GlobalTheory_ThetaTriple_index_ne_zero
import Theorems.hex_17.hex_21.Thm_GlobalTheory_ThetaTriple_nice_of_klat
import Theorems.hex_91.hex_21.Thm_GlobalTheory_WeilTheta_sd_of_moves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.WeilInter
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.WeilInter
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → δ ≠ 0 → ∀ (N N' : ℕ) (e0 : VC D N N' → ℂ) (W : WeilO D cc δ N N' e0) (g h k : GA D N) (g' h' k' : GA D N') (L₁ L₂ M₁ M₂ : Lat D N) (L₁' L₂' M₁' M₂' : Lat D N'), Moves D (h : GL (Fin N) (AE D)) L₁ → Moves D (h' : GL (Fin N') (AE D)) L₁' → Moves D ((g * h : GA D N) : GL (Fin N) (AE D)) L₂ → Moves D ((g' * h' : GA D N') : GL (Fin N') (AE D)) L₂' → Moves D (k : GL (Fin N) (AE D)) M₁ → Moves D (k' : GL (Fin N') (AE D)) M₁' → Moves D ((g * k : GA D N) : GL (Fin N) (AE D)) M₂ → Moves D ((g' * k' : GA D N') : GL (Fin N') (AE D)) M₂' → ∀ F ∈ Th D (tor0 D cc δ) L₁ L₁', W.Om g g' (Iop D (tor0 D cc δ) (La D (tor0 D cc δ) L₁ L₁') (La D (tor0 D cc δ) M₁ M₁') F) = Iop D (tor0 D cc δ) (La D (tor0 D cc δ) L₂ L₂') (La D (tor0 D cc δ) M₂ M₂') (W.Om g g' F) := by
  intro D cc δ hc hδ N N' e0 W g h k g' h' k' L₁ L₂ M₁ M₂ L₁' L₂' M₁' M₂' a1 a1' a2 a2' b1 b1' b2 b2' F hF
  obtain ⟨t1, t2, t3, -⟩ := GlobalTheory.T.thetaFunctions_all_levels_closure D cc δ hc N N'
  have hFT := t1 _ _ (sd_of_moves a1) (sd_of_moves a1') F hF
  have hG := GlobalTheory.T.weilRepresentation_theta_moved_lattice D cc δ hc N N' e0 W g h g' h' L₁ L₂ L₁' L₂' a1 a1' a2 a2' F hF
  obtain ⟨f, f1, f2, f3⟩ := GlobalTheory.T.exists_thetaLattice_correspondence_weilOperator D cc δ hc hδ N N' e0 W g h k g' h' k' L₁ L₂ M₁ M₂ L₁' L₂' M₁' M₂'
    a1 a1' a2 a2' b1 b1' b2 b2' F hFT
  have kA1 := klat (tor0 D cc δ) a1 a1'
  have kA2 := klat (tor0 D cc δ) a2 a2'
  have kB1 := klat (tor0 D cc δ) b1 b1'
  have kB2 := klat (tor0 D cc δ) b2 b2'
  have nA2 := GlobalTheory.ThetaTriple.nice_of_klat hc kA2
  have nB1 := GlobalTheory.ThetaTriple.nice_of_klat hc kB1
  have nB2 := GlobalTheory.ThetaTriple.nice_of_klat hc kB2
  haveI i1 := AddSubgroup.fintypeOfIndexNeZero (GlobalTheory.ThetaTriple.index_ne_zero hc kA1 kB1)
  haveI i2 := AddSubgroup.fintypeOfIndexNeZero (GlobalTheory.ThetaTriple.index_ne_zero hc kA2 kB2)
  have hb := quot_bijective _ _ _ _ f f2 f3
  have hi : ((La D (tor0 D cc δ) L₁ L₁').addSubgroupOf (La D (tor0 D cc δ) M₁ M₁')).index =
      ((La D (tor0 D cc δ) L₂ L₂').addSubgroupOf (La D (tor0 D cc δ) M₂ M₂')).index :=
    Nat.card_congr (Equiv.ofBijective _ hb)
  have hW : ∀ x : La D (tor0 D cc δ) M₁ M₁', Wd D (tor0 D cc δ) (x : VC D N N') F ∈ TT D (tor0 D cc δ) N N' := by
    intro x
    obtain ⟨z, hz, -⟩ := exists_pt_of_mem_La_moved D (GlobalTheory.InducedType.induced_type D).1 cc δ hc.1.1 N N' k k'
      M₁ M₁' b1 b1' x x.2
    rw [hz]
    exact t2 z F hFT
  obtain ⟨s1, s2⟩ := om_sum W t3 g g' Finset.univ
    (fun q : La D (tor0 D cc δ) M₁ M₁' ⧸ (La D (tor0 D cc δ) L₁ L₁').addSubgroupOf (La D (tor0 D cc δ) M₁ M₁') =>
      Wd D (tor0 D cc δ) ((Quotient.out q : La D (tor0 D cc δ) M₁ M₁') : VC D N N') F) (fun q => hW _)
  rw [iop_sum _ nB1, iop_sum _ nB2, W.smul g g' _ _ s1, s2, hi]
  congr 1
  refine Fintype.sum_bijective _ hb _ _ fun q => ?_
  rw [f1]
  refine wd_congr nA2 nB2 hG (f _).2 (Subtype.property _) ?_
  have := (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (f (Quotient.out q)) : La D (tor0 D cc δ) M₂ M₂' ⧸
    (La D (tor0 D cc δ) L₂ L₂').addSubgroupOf (La D (tor0 D cc δ) M₂ M₂'))).symm
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] at this
  exact this
end GlobalTheory.WeilInter
