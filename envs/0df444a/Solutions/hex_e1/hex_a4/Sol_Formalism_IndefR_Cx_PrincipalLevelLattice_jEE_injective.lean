-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.jEE_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:15.310783+00:00
-- url     : https://prove2.me/submissions/8456f0d1-e9b3-4de5-8aad-971fdc18a778

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_6d.hex_ba.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_jEEx_injective
import Theorems.hex_d5.hex_b9.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_e_jEE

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
theorem _root_.solution (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ)
    (hc : ∀ a, Bs.v0.embedding a = c (σ a)) : Function.Injective (jEE X cr b h2 I hn σ hc) := by
  intro x y hxy
  apply jEEx_injective X cr b h2 Bs.v0.embedding
  rw [← e_jEE X cr b h2 I hn σ hc x, ← e_jEE X cr b h2 I hn σ hc y, hxy]
end Formalism.IndefR.Cx.PrincipalLevelLattice
