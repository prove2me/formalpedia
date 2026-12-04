-- Prove2me | solution 1 for Formalism.IndefR.Cx.proviso_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:34:19.187595+00:00
-- url     : https://prove2.me/submissions/db1ff6fb-d55f-4658-a416-b084d245c30a

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Theorems.hex_6d.hex_18.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_eig_rat
import Theorems.hex_98.hex_8e.Thm_Formalism_L2_DIV_DefFam_blockHyp_lift
import Theorems.hex_64.hex_2b.Thm_Formalism_L2_DIV_DefFam_side_Proviso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)
namespace Formalism.IndefR.Cx
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (hH : HeckeRatL A) (P : Subgroup G) (ψ : P →* Kˣ)
    {C : ∀ j : Fin m, ((A.fam.L j A.fam.μ0).Pl × ℕ → K) → Prop} (hC : LiftsEig A X P ψ C) :
    (A.fam.side P ψ X.zs).Proviso :=
  A.fam.side_Proviso hOk P ψ X.zs fun j => by
    show SubHasRatBasis ((A.fam.L j A.fam.μ0).Z0 (A.fam.lvlA P ψ) (X.Zl j A.fam.μ0))
    rw [hC j]
    exact EigenprojectionMatrices.eig_rat (A.fam.blockHyp_lift hOk P ψ j A.fam.μ0) (hH j) (C j)
end Formalism.IndefR.Cx
