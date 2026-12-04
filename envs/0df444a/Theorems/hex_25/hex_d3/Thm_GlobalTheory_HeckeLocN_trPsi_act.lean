-- Prove2me | Theorems.hex_25.hex_d3.Thm_GlobalTheory_HeckeLocN_trPsi_act
-- name    : GlobalTheory.HeckeLocN.trPsi_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:28:21.318646+00:00
-- url     : https://prove2.me/theorems/25d3d8c6-46f1-5260-ae19-45e2ee14451f
-- title:
--   Hecke Loc N: tr Psi act
-- statement:
--   The Hecke Loc N construction uses the tr Psi act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptySpec.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptySpec.lean#L56-L61

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_20.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySpec
import Theorems.hex_38.hex_b6.Thm_Formalism_L2_Fam_NPC_partCompl_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocN
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {B : LocBase0 H what₂} {i : LocT B} {j : ℕ} {w : what₂.places.Pl}
  (h : jOf B i = j ∧ wOf B i = w)
variable (hC : PartCompl B) (hL : MtLoc B hC)

theorem GlobalTheory.HeckeLocN.trPsi_act (hs : HeckeStd0 B) (hd : FinDimV B) (hL : MtLoc B (partCompl_of hs hd)) (hAct : ActEx B (partCompl_of hs hd))
    (hA : ActHK B hs hd hL hAct) (v : PlE H) (k : ℕ) (hvk : GenAt0 H (what₂.places.resChar w) (B.Qw w) v k) (z) :
    trPsi h _ hL (((actC B (partCompl_of hs hd) hAct i) (hTOf B i v k)).baseChange (FractionRing (OOf B i)) z) =
      B.hK j w v k (trPsi h _ hL z) := by sorry
