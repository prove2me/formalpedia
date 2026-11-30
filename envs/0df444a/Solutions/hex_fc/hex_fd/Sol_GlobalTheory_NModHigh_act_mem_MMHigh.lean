-- Prove2me | solution 1 for GlobalTheory.NModHigh.act_mem_MMHigh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:00:05.162854+00:00
-- url     : https://prove2.me/submissions/b865edd0-0ab8-4afa-81b9-c69b27d62d05

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_2f.hex_65.Thm_GlobalTheory_NModHigh_smul_mem_MMHigh
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_BK_Descent_act_mem_ext
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_BK_rot_S


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_404
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (g : TameGal K l e a)
    {v : Vec K a ι} (hv : v ∈ MMHigh P) : Δ.act g v ∈ MMHigh P := by
  change v ∈ SHigh O K l e • P.MM at hv
  refine Submodule.smul_induction_on (p := fun v => Δ.act g v ∈ MMHigh P) hv ?_ ?_
  · intro s hs m hm
    have h0 : (s • m : Vec K a ι) = (fun _ : ZMod a => (s : K⟦X⟧)) • m := by
      funext τ i
      rfl
    rw [h0, Δ.act_smul_tot]
    refine smul_mem_MMHigh P (fun τ => ⟨rot_S.ringAct_mem g (fun _ => s.2) τ, ?_⟩)
      (Δ.act_mem_ext g (A_le_S l e) rot_S hm)
    show (X : K⟦X⟧) ^ (l * e) ∣ rescale (g.root τ) (s : K⟦X⟧)
    obtain ⟨t, ht⟩ := mem_SHigh.1 hs
    rw [ht, map_mul, map_pow, rescale_X, mul_pow]
    exact Dvd.dvd.mul_right (dvd_mul_left _ _) _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
end GlobalTheory.NModHigh
