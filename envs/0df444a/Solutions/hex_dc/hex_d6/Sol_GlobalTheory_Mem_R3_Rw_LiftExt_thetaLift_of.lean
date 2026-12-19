-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.LiftExt.thetaLift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:45:28.963052+00:00
-- url     : https://prove2.me/submissions/2218e708-26d4-4252-8a57-9c1697f640af

import Mathlib
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftAtReferenceTupleOverEnlargedBase
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory.Mem.KeepRef GlobalTheory.Mem.R3.Rw.WeilExt
open Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.LiftExt
variable {B B' : Base} {C : Cols B} {C' : Cols B'} {a : Late B C} {a' : Late B' C'}
  {V W : HSp a.D} {V' W' : HSp a'.D} {S : a.D.what₂.Tau → SPar} {S' : a'.D.what₂.Tau → SPar} {M : DSModel W S} {M' : DSModel W' S'}
namespace GlobalTheory.Mem.R3.Rw.LiftExt




theorem _root_.solution (hP : B'.toPre = B.toPre) (hV : HEq V' V) (hW : HEq W' W) (h : DSTie M' M)
    {Wl : Submodule ℂ (MMap M)} {Wl' : Submodule ℂ (MMap M')} (hWl : HEq Wl' Wl) {θ : InfFam a.D} {θ' : InfFam a'.D} (hθ : HEq θ' θ)
    {ψ : AddChar (AF a.D.host.F) ℂ} {ψ' : AddChar (AF a'.D.host.F) ℂ} (hψ : HEq ψ' ψ) {c : CoefA V} {c' : CoefA V'}
    (c1 : HEq c'.W c.W) (c2 : HEq c'.ρ c.ρ) (c3 : HEq c'.nW c.nW) (c4 : HEq c'.iW c.iW)
    {BV BV'} (hBV : HEq BV' BV) {io io'} (hio : HEq io' io) {H H'} (hH : HEq H' H) {ν ν'} (hν : HEq ν' ν) {fd fd'} (hfd : HEq fd' fd)
    {ω ω'} (hω : HEq ω' ω) {v v'} (hv : HEq v' v) {th th'} (hth : HEq th' th)
    (h0 : ThetaLift M Wl θ ψ c BV io H ν fd ω v th) : ThetaLift M' Wl' θ' ψ' c' BV' io' H' ν' fd' ω' v' th' := by
  set_option backward.isDefEq.lazyProjDelta false in
  ((
  rcases B' with ⟨P'⟩
  change P' = B.toPre at hP
  subst hP
  ((
  have e : @Eq (type_of% W') (by (exact ((W) :))) W' := by (exact ((@eq_of_heq (type_of% W') W' (by (exact ((W) :))) (by (exact (hW :)))).symm :))
  clear hW
  subst e))
  obtain ⟨H', s', l', ε', f', _, _, _, _⟩ := M'
  rename_i n' i' _ _ _ _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  ((
  have e : @Eq (type_of% H') (by (exact ((M.H) :))) H' := by (exact ((@eq_of_heq (type_of% H') H' (by (exact ((M.H) :))) (by (exact (h1 :)))).symm :))
  clear h1
  subst e))
  ((
  have e : @Eq (type_of% n') (by (exact ((M.nacg) :))) n' := by (exact ((@eq_of_heq (type_of% n') n' (by (exact ((M.nacg) :))) (by (exact (h2 :)))).symm :))
  clear h2
  subst e))
  ((
  have e : @Eq (type_of% i') (by (exact ((M.ips) :))) i' := by (exact ((@eq_of_heq (type_of% i') i' (by (exact ((M.ips) :))) (by (exact (h3 :)))).symm :))
  clear h3
  subst e))
  ((
  have e : @Eq (type_of% s') (by (exact ((M.σ) :))) s' := by (exact ((@eq_of_heq (type_of% s') s' (by (exact ((M.σ) :))) (by (exact (h4 :)))).symm :))
  clear h4
  subst e))
  ((
  have e : @Eq (type_of% l') (by (exact ((M.lam) :))) l' := by (exact ((@eq_of_heq (type_of% l') l' (by (exact ((M.lam) :))) (by (exact (h5 :)))).symm :))
  clear h5
  subst e))
  ((
  have e : @Eq (type_of% ε') (by (exact ((M.ε) :))) ε' := by (exact ((@eq_of_heq (type_of% ε') ε' (by (exact ((M.ε) :))) (by (exact (h6 :)))).symm :))
  clear h6
  subst e))
  ((
  have e : @Eq (type_of% f') (by (exact ((M.fr) :))) f' := by (exact ((@eq_of_heq (type_of% f') f' (by (exact ((M.fr) :))) (by (exact (h7 :)))).symm :))
  clear h7
  subst e))))
  ((
  ((
  have e : @Eq (type_of% V') (by (exact ((V) :))) V' := by (exact ((@eq_of_heq (type_of% V') V' (by (exact ((V) :))) (by (exact (hV :)))).symm :))
  clear hV
  subst e))
  obtain ⟨W₁, ρ₁⟩ := c'
  rename_i nW' iW' _
  dsimp only at c1 c2 c3 c4
  ((
  have e : @Eq (type_of% W₁) (by (exact ((c.W) :))) W₁ := by (exact ((@eq_of_heq (type_of% W₁) W₁ (by (exact ((c.W) :))) (by (exact (c1 :)))).symm :))
  clear c1
  subst e))
  ((
  have e : @Eq (type_of% nW') (by (exact ((c.nW) :))) nW' := by (exact ((@eq_of_heq (type_of% nW') nW' (by (exact ((c.nW) :))) (by (exact (c3 :)))).symm :))
  clear c3
  subst e))
  ((
  have e : @Eq (type_of% iW') (by (exact ((c.iW) :))) iW' := by (exact ((@eq_of_heq (type_of% iW') iW' (by (exact ((c.iW) :))) (by (exact (c4 :)))).symm :))
  clear c4
  subst e))
  ((
  have e : @Eq (type_of% ρ₁) (by (exact ((c.ρ) :))) ρ₁ := by (exact ((@eq_of_heq (type_of% ρ₁) ρ₁ (by (exact ((c.ρ) :))) (by (exact (c2 :)))).symm :))
  clear c2
  subst e))))
  ((
  have e : @Eq (type_of% Wl') (by (exact ((Wl) :))) Wl' := by (exact ((@eq_of_heq (type_of% Wl') Wl' (by (exact ((Wl) :))) (by (exact (hWl :)))).symm :))
  clear hWl
  subst e))
  ((
  have e : @Eq (type_of% θ') (by (exact ((θ) :))) θ' := by (exact ((@eq_of_heq (type_of% θ') θ' (by (exact ((θ) :))) (by (exact (hθ :)))).symm :))
  clear hθ
  subst e))
  ((
  have e : @Eq (type_of% ψ') (by (exact ((ψ) :))) ψ' := by (exact ((@eq_of_heq (type_of% ψ') ψ' (by (exact ((ψ) :))) (by (exact (hψ :)))).symm :))
  clear hψ
  subst e))
  ((
  have e : @Eq (type_of% BV') (by (exact ((BV) :))) BV' := by (exact ((@eq_of_heq (type_of% BV') BV' (by (exact ((BV) :))) (by (exact (hBV :)))).symm :))
  clear hBV
  subst e))
  ((
  have e : @Eq (type_of% io') (by (exact ((io) :))) io' := by (exact ((@eq_of_heq (type_of% io') io' (by (exact ((io) :))) (by (exact (hio :)))).symm :))
  clear hio
  subst e))
  ((
  have e : @Eq (type_of% H') (by (exact ((H) :))) H' := by (exact ((@eq_of_heq (type_of% H') H' (by (exact ((H) :))) (by (exact (hH :)))).symm :))
  clear hH
  subst e))
  ((
  have e : @Eq (type_of% ν') (by (exact ((ν) :))) ν' := by (exact ((@eq_of_heq (type_of% ν') ν' (by (exact ((ν) :))) (by (exact (hν :)))).symm :))
  clear hν
  subst e))
  ((
  have e : @Eq (type_of% fd') (by (exact ((fd) :))) fd' := by (exact ((@eq_of_heq (type_of% fd') fd' (by (exact ((fd) :))) (by (exact (hfd :)))).symm :))
  clear hfd
  subst e))
  ((
  have e : @Eq (type_of% ω') (by (exact ((ω) :))) ω' := by (exact ((@eq_of_heq (type_of% ω') ω' (by (exact ((ω) :))) (by (exact (hω :)))).symm :))
  clear hω
  subst e))
  ((
  have e : @Eq (type_of% v') (by (exact ((v) :))) v' := by (exact ((@eq_of_heq (type_of% v') v' (by (exact ((v) :))) (by (exact (hv :)))).symm :))
  clear hv
  subst e))
  ((
  have e : @Eq (type_of% th') (by (exact ((th) :))) th' := by (exact ((@eq_of_heq (type_of% th') th' (by (exact ((th) :))) (by (exact (hth :)))).symm :))
  clear hth
  subst e))
  exact (by with_unfolding_all exact (h0 :))
end GlobalTheory.Mem.R3.Rw.LiftExt
