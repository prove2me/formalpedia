-- Prove2me | Theorems.hex_27.hex_bd.Thm_P2M_GlobalTheory_finitePartMap___41a4a78d82b8
-- name    : P2M_GlobalTheory_finitePartMap___41a4a78d82b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:01:49.554463+00:00
-- url     : https://prove2.me/theorems/27bdbfac-d38a-5c94-b416-c8b44d2e98ce
-- title:
--   P2 M Global Theory finite Part Map   41a4a78d82b8: P2 M Global Theory finite Part Map   41a4a78d82b8
-- statement:
--   The P2 M Global Theory finite Part Map   41a4a78d82b8 construction uses the P2 M Global Theory finite Part Map   41a4a78d82b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinitePartLePreimageOfClosedFibreSubset.lean#L278-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinitePartLePreimageOfClosedFibreSubset.lean#L278-L281

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct CategoryTheory Limits AlgebraicGeometry
universe u
variable {R : CommRingCat.{u}} [HenselianLocalRing R] {X Y Z : Scheme.{u}}

theorem P2M_GlobalTheory_finitePartMap___41a4a78d82b8 (g : Y ⟶ Spec R) (f : X ⟶ Spec R) [LocallyOfFiniteType f]
    [LocallyQuasiFinite f] (h : Y ⟶ X) (w : h ≫ f = g) :
    finitePartMap g f h w ≫ (finitePart f).ι = (finitePart g).ι ≫ h := by sorry

alias «GlobalTheory».«finitePartMap_ι» := P2M_GlobalTheory_finitePartMap___41a4a78d82b8
