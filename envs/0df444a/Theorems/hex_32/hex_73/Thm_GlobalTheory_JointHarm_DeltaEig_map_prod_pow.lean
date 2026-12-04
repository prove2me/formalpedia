-- Prove2me | Theorems.hex_32.hex_73.Thm_GlobalTheory_JointHarm_DeltaEig_map_prod_pow
-- name    : GlobalTheory.JointHarm.DeltaEig.map_prod_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:47.545014+00:00
-- url     : https://prove2.me/theorems/3273a84d-0277-5c79-96dc-7fbf49dc7834
-- title:
--   Delta Eig: map prod pow
-- statement:
--   The Delta Eig construction uses the map prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L228-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L228-L232

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.JointHarm.DeltaEig.map_prod_pow {R : Type} [CommRing R] [Algebra ℂ R] (φ : R →ₐ[ℂ] R) (S : Finset ℕ) (x : ℕ → R) (c : ℕ → ℂ)
    (d : ℕ → ℕ) (h : ∀ i ∈ S, φ (x i) = c i • x i) :
    φ (∏ i ∈ S, x i ^ d i) = (∏ i ∈ S, c i ^ d i) • ∏ i ∈ S, x i ^ d i := by sorry
