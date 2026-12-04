-- Prove2me | Theorems.hex_0c.hex_46.Thm_GlobalTheory_GalLift_rescale_span_top
-- name    : GlobalTheory.GalLift.rescale_span_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:57:30.263113+00:00
-- url     : https://prove2.me/theorems/0c461eb8-9fc0-599d-92ca-a58fac5fcd29
-- title:
--   Gal Lift: rescale span top
-- statement:
--   The Gal Lift construction uses the rescale span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L81-L94

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GalLift
variable {K S V W W' : Type} [Field K] [AddCommGroup S] [Module K S] [AddCommGroup V] [Module K V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

theorem GlobalTheory.GalLift.rescale_span_top {κ : Type} [Finite κ] (b : Module.Basis κ K V) (σ : K →+* ℂ) (c : V →ₛₗ[σ] W) (φ : V ≃ₗ[K] V)
    (h : Submodule.span ℂ (Set.range fun a => c (b a)) = ⊤) :
    Submodule.span ℂ (Set.range fun a => c (φ (b a))) = ⊤ := by sorry
