-- Prove2me | solution 1 for GlobalTheory.ThetaFiresLinear.exists_linear_choice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:36:34.599831+00:00
-- url     : https://prove2.me/submissions/e39ceecf-7c7b-47b5-9596-175ff9131419

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_fc.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ThetaKernelFiring
import Definitions.hex_42.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaPrimeMultiplicity
import Definitions.hex_05.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaPrimeMultOfFiresAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaFiresLinear
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {G' H' S' Sinf TK Tau : Type} [MeasurableSpace H'] [AddCommGroup S'] [Module ℂ S'] [AddCommGroup Sinf] [Module ℂ Sinf]
  [AddCommGroup TK] [Module ℂ TK] [AddCommGroup Tau] [Module ℂ Tau]
theorem solution {X M N : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (W : Submodule ℂ M) (r : M →ₗ[ℂ] N) (u : X →ₗ[ℂ] N)
    (h : ∀ x, ∃ m ∈ W, r m = u x) : ∃ y : X →ₗ[ℂ] M, (∀ x, y x ∈ W) ∧ ∀ x, r (y x) = u x := by
  choose m hm hr using h
  let b := Module.Basis.ofVectorSpace ℂ X
  let y' : X →ₗ[ℂ] W := b.constr ℂ fun k => ⟨m (b k), hm _⟩
  refine ⟨W.subtype ∘ₗ y', fun x => (y' x).2, fun x => ?_⟩
  have : r ∘ₗ W.subtype ∘ₗ y' = u := b.ext fun k => by
    simp only [LinearMap.comp_apply, y', Module.Basis.constr_basis, Submodule.subtype_apply, hr]
  exact LinearMap.congr_fun this x
