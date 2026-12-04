-- Prove2me | Theorems.hex_45.hex_41.Thm_GlobalTheory_SplitHecke_HeckeComp_fin_mulVec
-- name    : GlobalTheory.SplitHecke.HeckeComp.fin_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:06.669135+00:00
-- url     : https://prove2.me/theorems/4541dc21-bb0c-551d-8b77-a61f1086116a
-- title:
--   Hecke Comp: fin mul Vec
-- statement:
--   The Hecke Comp construction uses the fin mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeElementComponentMemStandardDoubleCoset.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeElementComponentMemStandardDoubleCoset.lean#L113-L119

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_7b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitHecke GlobalTheory.SplitHecke.HeckeComp
variable {D : D7}

theorem GlobalTheory.SplitHecke.HeckeComp.fin_mulVec {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ} (e : A)
    (M : Matrix (Fin n) (Fin n) A) (y : Fin n → A) :
    (fun i => φ (e * (M *ᵥ y) i)) = M.map φ *ᵥ (fun i => φ (e * y i)) := by sorry
