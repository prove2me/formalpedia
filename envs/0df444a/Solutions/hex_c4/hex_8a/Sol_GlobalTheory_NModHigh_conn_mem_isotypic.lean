-- Prove2me | solution 1 for GlobalTheory.NModHigh.conn_mem_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:32:40.15529+00:00
-- url     : https://prove2.me/submissions/d6205ef6-f39b-4e95-979e-482eceb885ea

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_0e.hex_39.Thm_GlobalTheory_BK_Descent_act_conn
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_02.hex_29.Thm_GlobalTheory_BK_N_apply
import Theorems.hex_c2.hex_40.Thm_GlobalTheory_BK_PhiMod_conn_smul_tot
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_404
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (c : ZMod e) {v : Vec K a ι}
    (hv : v ∈ Δ.isotypic c) : P.conn v ∈ Δ.isotypic c := by
  intro ζ τ
  have h1 : Δ.act (TameGal.inertia ζ) v =
      (fun τ => C ((TameGal.inertia ζ : TameGal K l e a).root τ ^ c.val)) • v := by
    funext τ' j
    rw [hv ζ τ']
    simp [smul_eq_C_mul]
  have h2 : NTot (fun τ => C ((TameGal.inertia ζ : TameGal K l e a).root τ ^ c.val)) = 0 := by
    funext τ'
    simp [NTot, N_apply]
  rw [Δ.act_conn, h1, P.conn_smul_tot, h2, zero_smul, zero_add]
  funext j
  simp [smul_eq_C_mul]
end GlobalTheory.NModHigh
