-- Prove2me | Theorems.hex_44.hex_01.Thm_GlobalTheory_TameEig_residue_ne_one
-- name    : GlobalTheory.TameEig.residue_ne_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:19.619754+00:00
-- url     : https://prove2.me/theorems/4401c7f3-55bb-5b94-89a6-96c5a6540570
-- title:
--   Tame Eig: residue ne one
-- statement:
--   The Tame Eig construction uses the residue ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenPeriodOfLocalGlobal.lean#L84-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenPeriodOfLocalGlobal.lean#L84-L132

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSemisimpleGaloisRepWeightsStatement
import Definitions.hex_4c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisOfUnramifiedMatchStatement
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterTrivialAtWildOfCoprimePowStatement
import Definitions.hex_4c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOneStatement
import Definitions.hex_53.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobal
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameEig
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem GlobalTheory.TameEig.residue_ne_one (N : NData R H what₂) (i : N.Loc)
    (w : PlE H) (hS : w ∈ N.S i) (q : ℕ) (hq : q.Prime) (hq15 : q % 15 = 1) (hw : w ∈ placesOver H.E q)
    (hDel : Nat.card ((Ine (F := H.E) (N.plOm.1 w)).map (N.chi i 1)) = 15) :
    IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w)) ≠ 1 := by sorry
