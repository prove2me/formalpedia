-- Prove2me | solution 1 for Formalism.L2.Col.nz_sg_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:56.907252+00:00
-- url     : https://prove2.me/submissions/60923f3a-3434-425e-990d-e4646570f080

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Theorems.hex_aa.hex_11.Thm_Formalism_L2_Col_nz_coarseX
import Theorems.hex_0e.hex_80.Thm_Formalism_L2_Col_nz_sg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
variable {X : Fields} {Word : Type} {R : Ranks} {W : Wts X Word R}
namespace Formalism.L2.Col
theorem _root_.solution (hW : W.Ok) (τ : X.Tau) (a b : Fin (R.N R.m - 1)) (ha : R.r ≤ a.1) (hb : R.r ≤ b.1)
    (hab : coarse R.r (List.replicate R.m R.t) a.1 = coarse R.r (List.replicate R.m R.t) b.1) :
    (W.sgTrue τ).w (posX R a) = (W.sgTrue τ).w (posX R b) := by
  rw [nz_coarseX R ha a.2, nz_coarseX R hb b.2] at hab
  have h1 : (a.1 - R.r) / R.t = (b.1 - R.r) / R.t := by omega
  have h2 : ((W.sgTrue τ).w (posX R a) : ℚ) = ((W.sgTrue τ).w (posX R b) : ℚ) := by
    rw [nz_sg_val hW τ a ha, nz_sg_val hW τ b hb, h1]
  exact_mod_cast h2
end Formalism.L2.Col
