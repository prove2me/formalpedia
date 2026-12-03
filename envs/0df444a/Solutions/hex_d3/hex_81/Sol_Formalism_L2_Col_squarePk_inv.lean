-- Prove2me | solution 1 for Formalism.L2.Col.squarePk_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:21:30.159248+00:00
-- url     : https://prove2.me/submissions/36a0450a-f03e-4cf5-b3e6-f6d65e489812

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_65.hex_c8.Thm_Formalism_L2_Col_toGLm_mem_UJ
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_9c.hex_6a.Thm_Formalism_L2_DIV_pairInv
import Theorems.hex_b3.hex_ea.Thm_Formalism_L2_DIV_uJUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable (X : Fields) {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
namespace Formalism.L2.Col
theorem _root_.solution (hst : ∀ (τ : X.Tau) (x : X.E), X.emb τ (star x) = star (X.emb τ x)) (ga : UF X.E n)
    (x y : VV X.K lam) :
    (squarePk X lam L).pair ((squarePk X lam L).rho ga x) ((squarePk X lam L).rho ga y) = (squarePk X lam L).pair x y :=
  pairInv X.K X.Tau n lam _ _ (fun τ => (uJUnitary X.E X.K X.Tau n X.emb (starRingEnd X.E) τ
    (fun x => (hst τ x).symm) 1 _ (toGLm_mem_UJ ga)).1) x y
end Formalism.L2.Col
