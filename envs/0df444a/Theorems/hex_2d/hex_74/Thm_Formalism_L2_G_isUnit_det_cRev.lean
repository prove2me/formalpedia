-- Prove2me | Theorems.hex_2d.hex_74.Thm_Formalism_L2_G_isUnit_det_cRev
-- name    : Formalism.L2.G.isUnit_det_cRev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:35.107138+00:00
-- url     : https://prove2.me/theorems/2d74d184-06fd-5b60-98f8-d99a484e72d0
-- title:
--   G: is Unit det c Rev
-- statement:
--   The G construction uses the is Unit det c Rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/IsUnitDetBlockPreimage.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/IsUnitDetBlockPreimage.lean#L96-L99

import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix MvPolynomial
open scoped TensorProduct
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {Tau : Type} [Fintype Tau] {n : ℕ}

theorem Formalism.L2.G.isUnit_det_cRev (z : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) (hz : IsUnit z.det) : IsUnit (cRev P z).det := by sorry
