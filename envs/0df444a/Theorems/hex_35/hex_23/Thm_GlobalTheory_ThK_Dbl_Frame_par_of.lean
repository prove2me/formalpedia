-- Prove2me | Theorems.hex_35.hex_23.Thm_GlobalTheory_ThK_Dbl_Frame_par_of
-- name    : GlobalTheory.ThK.Dbl.Frame.par_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T21:01:36.634469+00:00
-- url     : https://prove2.me/theorems/3523fafd-8f12-53b5-acb3-f18ea9b5849c
-- title:
--   Frame: par of
-- statement:
--   The Frame construction uses the par of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameConj.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameConj.lean#L51-L59

import Mathlib
import Definitions.hex_f0.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameB
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSiegelHProjArchEq
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
open Formalism.UG (bc)
variable {S R β : Type} [CommRing S] [CommRing R] [Fintype β] [DecidableEq β]

theorem GlobalTheory.ThK.Dbl.Frame.par_of (f : S →+* R) {b : GL (β ⊕ β) S} {b' : GL (β ⊕ β) R} {X : Matrix (β ⊕ β) β R}
    (h : b.1 * (Matrix.fromRows 1 0 : Matrix (β ⊕ β) β S) = diagCols β) (h' : b'.1 * (Matrix.fromRows 1 0 : Matrix (β ⊕ β) β R) = X) :
    (b' * (bc f b)⁻¹).1 * (diagCols β : Matrix (β ⊕ β) β R) = X := by sorry
