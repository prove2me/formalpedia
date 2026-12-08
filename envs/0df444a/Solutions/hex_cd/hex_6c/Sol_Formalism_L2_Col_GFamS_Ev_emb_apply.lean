-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.emb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:24:47.216788+00:00
-- url     : https://prove2.me/submissions/0b7cf511-20e3-4ccd-99c1-fe81bffd8f8a

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFamS.Ev
theorem _root_.solution (φ : F.Forms) (c : F.Cl) :
    E.emb φ c = E.ev (((φ c.1 : (F.mem c.1).EqFun) : F.D c.1 → F.V) ((F.sec c.1).rep c.2)) := rfl
end Formalism.L2.Col.GFamS.Ev
