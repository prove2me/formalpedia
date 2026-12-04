-- Prove2me | Theorems.hex_44.hex_ac.Thm_Formalism_L2_Forms_bZg_eq_mul
-- name    : Formalism.L2.Forms.bZg_eq_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:01:09.183572+00:00
-- url     : https://prove2.me/theorems/44acf3c8-d247-571a-b44b-0eba9647f115
-- title:
--   Forms: b Zg eq mul
-- statement:
--   The Forms construction uses the b Zg eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrProof.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrProof.lean#L94-L103

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix MvPolynomial
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.Forms.bZg_eq_mul (z0 : Fin (D.R.N D.R.m) → D.host.E) (B' : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E) :
    bZg u z0 B' = bZ u z0 * dgE B' := by sorry
