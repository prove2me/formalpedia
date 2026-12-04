-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.principal_hermitian_lattice_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:20:18.145184+00:00
-- url     : https://prove2.me/submissions/89509e19-6deb-4224-93a3-87993ff115d3

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_f3.hex_bf.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_frames
import Theorems.hex_91.hex_5a.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_RR_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (hW : (lv (fc X.zs) b).WF) (h0 : X.H0) (h2 : X.H2 cr b) (hr : X.RATmu cr b) (hp : X.H4pos) :
    (principalHermitianLattice X cr b).Good := by
  obtain ⟨hL, -⟩ := RR_lattice X cr b hW h0 h2 hr
  exact ⟨frames X cr b hW h2 hp, hL.fg, hL.span_eq_top⟩
end Formalism.IndefR.Cx.PrincipalLevelLattice
