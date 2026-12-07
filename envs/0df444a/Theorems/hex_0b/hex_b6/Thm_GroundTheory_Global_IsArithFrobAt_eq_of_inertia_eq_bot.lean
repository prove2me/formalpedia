-- Prove2me | Theorems.hex_0b.hex_b6.Thm_GroundTheory_Global_IsArithFrobAt_eq_of_inertia_eq_bot
-- name    : GroundTheory.Global.IsArithFrobAt.eq_of_inertia_eq_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:42.767926+00:00
-- url     : https://prove2.me/theorems/0bb64106-fe01-5488-a6b4-ee5f5d76099c
-- title:
--   Is Arith Frob At: eq of inertia eq bot
-- statement:
--   The Is Arith Frob At construction uses the eq of inertia eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDim.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDim.lean#L96-L101

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField WithZero
noncomputable section

theorem GroundTheory.Global.IsArithFrobAt.eq_of_inertia_eq_bot {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S}
    (hI : Q.inertia G = ⊥) {σ σ' : G} (h : IsArithFrobAt R σ Q) (h' : IsArithFrobAt R σ' Q) :
    σ = σ' := by sorry
