-- Prove2me | solution 1 for Formalism.L2.DIV.pairVr_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:21.146931+00:00
-- url     : https://prove2.me/submissions/3d18d235-67db-4b66-9e3a-95c0f122cf53

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_83.hex_24.Thm_Formalism_L2_DIV_isUnit_det_gramKd
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e4.hex_75.Thm_Formalism_L2_DIV_pairNondeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)
variable [StarRing K]
namespace Formalism.L2.DIV
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (hJ : IsUnit J.det) : (pairVr emb lam J).Nondegenerate :=
  pairNondeg K ι n lam _ (isUnit_det_gramKd emb J hJ)
end Formalism.L2.DIV
