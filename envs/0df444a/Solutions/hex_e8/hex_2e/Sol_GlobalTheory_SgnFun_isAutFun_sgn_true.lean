-- Prove2me | solution 1 for GlobalTheory.SgnFun.isAutFun_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:31.395312+00:00
-- url     : https://prove2.me/submissions/3d1c1fc0-48df-47d0-80ad-f1f671d76f6c

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_2c.hex_bf.Thm_GlobalTheory_Grid_continuous_ofSgn
import Theorems.hex_1d.hex_d7.Thm_GlobalTheory_Grid_continuous_ofSgn_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
theorem solution (hL : SgnLaw θ true V) (φ : GA D V → ℂ) :
    IsAutFun (sgn true V) (fun g => φ (ofSgn true V g)) ↔ IsAutFun V φ := by
  constructor
  · rintro ⟨hl, ⟨U, hU, hk⟩, hc⟩
    refine ⟨fun γ hγ g => ?_, ⟨U.comap (ofSgn true V).symm.toMonoidHom, (continuous_ofSgn_symm true V).isOpen_preimage _ hU,
      fun k hk1 hk2 g => ?_⟩, ?_⟩
    · have h := hl ((ofSgn true V).symm γ) ((hL.rat _).2 (by simpa using hγ)) ((ofSgn true V).symm g)
      simpa [map_mul] using h
    · have h := hk ((ofSgn true V).symm k) hk1 ((hL.fin _).2 (by simpa using hk2)) ((ofSgn true V).symm g)
      simpa [map_mul] using h
    · have h : Continuous ((fun g => φ (ofSgn true V g)) ∘ (ofSgnH V).symm) := hc.comp (ofSgnH V).symm.continuous
      convert h using 1
      funext g
      simp [Function.comp, ofSgnH]
  · rintro ⟨hl, ⟨U, hU, hk⟩, hc⟩
    refine ⟨fun γ hγ g => ?_, ⟨U.comap (ofSgn true V).toMonoidHom, (continuous_ofSgn true V).isOpen_preimage _ hU,
      fun k hk1 hk2 g => ?_⟩, hc.comp (continuous_ofSgn true V)⟩
    · simp only [map_mul]
      exact hl _ ((hL.rat γ).1 hγ) _
    · simp only [map_mul]
      exact hk _ hk1 ((hL.fin k).1 hk2) _
