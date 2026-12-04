-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.RR_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:05.903462+00:00
-- url     : https://prove2.me/submissions/f104afb0-aac1-47b5-b46a-d9b58bfe9849

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_d1.hex_69.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_mem_matLat_iff
import Theorems.hex_b6.hex_1d.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_RR_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (X b)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (hW : (lv (fc X.zs) b).WF) (h0 : X.H0) (h2 : X.H2 cr b) (hr : X.RATmu cr b)
    (x : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    x ∈ (principalHermitianLattice X cr b).L ↔ ∀ w : HeightOneSpectrum (𝓞 K), ∃ d : 𝓞 K, d ∉ w.asIdeal ∧
      d • x ∈ Submodule.span (𝓞 K) {y | jEEx X cr b Bs.v0.embedding y ∈
        (fun z => X.iC cr b (X.μ w) (cpt Bs.v0.embedding z)) '' ((lv (fc X.zs) b).abelian₂ (X.μ w))} := by
  have hs : ∀ t, Submodule.span (𝓞 K) {y | jEEx X cr b Bs.v0.embedding y ∈
      (fun z => X.iC cr b t (cpt Bs.v0.embedding z)) '' ((lv (fc X.zs) b).abelian₂ t)} =
      matLat (X.rowMat cr b t) ((lv (fc X.zs) b).abelian₂ t) := fun t => by
    have : {y | jEEx X cr b Bs.v0.embedding y ∈
        (fun z => X.iC cr b t (cpt Bs.v0.embedding z)) '' ((lv (fc X.zs) b).abelian₂ t)} =
        (matLat (X.rowMat cr b t) ((lv (fc X.zs) b).abelian₂ t) : Set _) := by
      ext y; exact (mem_matLat_iff X cr b h2 hr t y).symm
    rw [this, Submodule.span_eq]
  simp only [hs]
  exact RR_mem X cr b hW h0 h2 hr x
end Formalism.IndefR.Cx.PrincipalLevelLattice
