-- Prove2me | Theorems.hex_09.hex_e4.Thm_LateralTheory_KummerTheory_ShSectPf_alg_sect
-- name    : LateralTheory.KummerTheory.ShSectPf.alg_sect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:56.529778+00:00
-- url     : https://prove2.me/theorems/09e4100f-27bd-42cc-be51-a2dc8849ef02
-- title:
--   Sh Sect Pf: alg sect
-- statement:
--   The Sh Sect Pf construction uses the alg sect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ShSectPf.lean#L13-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ShSectPf.lean#L13-L77

import Definitions.hex_f3.hex_d4.Def_Development_EtaleCohomology_KummerTheory_SecSHPf
import Definitions.hex_14.hex_61.Def_Development_EtaleCohomology_KummerTheory_ShSectPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ShSectPf

theorem LateralTheory.KummerTheory.ShSectPf.alg_sect (A B : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    [CommRing B] [Algebra A B] [Algebra.Etale A B] (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.comap (algebraMap A B) = maximalIdeal A) : Nonempty (B →ₐ[A] A) := by sorry
