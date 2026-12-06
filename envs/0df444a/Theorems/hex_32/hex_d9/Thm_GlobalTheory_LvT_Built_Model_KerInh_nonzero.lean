-- Prove2me | Theorems.hex_32.hex_d9.Thm_GlobalTheory_LvT_Built_Model_KerInh_nonzero
-- name    : GlobalTheory.LvT.Built.Model.KerInh.nonzero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:52.291264+00:00
-- url     : https://prove2.me/theorems/32d91e8d-9195-557b-b23d-97b43bc95d98
-- title:
--   Ker Inh: nonzero
-- statement:
--   The Ker Inh construction uses the nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L353-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L353-L360

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.LvT.Built.Model.KerInh
variable {D : D7} {u : D.what₂.Word} (B : Dat D u)

theorem GlobalTheory.LvT.Built.Model.KerInh.nonzero (i : ℕ) (h0 : (B.I.S i).Free) (h1 : (B.I.S (i+1)).Free) (c : (B.I.S i).Cl) (c' : (B.I.S (i+1)).Cl)
    (hs : ∀ τ, 0 ≤ shiftOf (B.lam i) τ + B.ch.C.sSharp i τ) (ht : ∀ τ, shiftOf (B.lam (i+1)) τ = - B.ch.C.sDiv i τ) :
    ∃ k : (B' B).Ker i, Dat.KerEq k ∧ k ≠ 0 := by sorry
