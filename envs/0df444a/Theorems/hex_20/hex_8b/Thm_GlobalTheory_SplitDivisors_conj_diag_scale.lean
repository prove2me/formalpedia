-- Prove2me | Theorems.hex_20.hex_8b.Thm_GlobalTheory_SplitDivisors_conj_diag_scale
-- name    : GlobalTheory.SplitDivisors.conj_diag_scale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:51.312436+00:00
-- url     : https://prove2.me/theorems/208bb3e1-b1cf-5952-9afe-b278305b0abf
-- title:
--   Split Divisors: conj diag scale
-- statement:
--   The Split Divisors construction uses the conj diag scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsInvHeckeElementSplitPlace.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsInvHeckeElementSplitPlace.lean#L49-L58

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_9c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMulStatement
import Definitions.hex_a3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFactsStatement
import Definitions.hex_2c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletedLatticeBasisAtPrimeStatement
import Definitions.hex_87.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponentStatement
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_b1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlace
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDivisors
variable {R : Type} [CommRing R] {n : ℕ} {ε : R} {A B C : Matrix (Fin n) (Fin n) R}

theorem GlobalTheory.SplitDivisors.conj_diag_scale (hε : ε * ε = ε) (h2 : ε • (C * B) = ε • (1 : Matrix (Fin n) (Fin n) R)) (d d' : Fin n → R)
    (x : R) (hd : ∀ i, d i * d' i = x) (hA : ε • A = ε • (B * Matrix.diagonal d * C)) {y z : Fin n → R}
    (h : (fun a => ε * y a) = fun a => ε * B.mulVec z a) :
    (fun a => ε * (x * y a)) = fun a => ε * A.mulVec (fun a => ε * B.mulVec (fun i => d' i * z i) a) a := by sorry
