-- Prove2me | solution 1 for GlobalTheory.KeyOriginRetract.mem_originIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:14:12.437373+00:00
-- url     : https://prove2.me/submissions/ab6bf19e-91c7-4557-a885-be94c3eb8a4d

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_24.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittingDatumBaseChangeLocalEnlargementStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingModTEmbedsStrictHenselianStatement
import Definitions.hex_9d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnlargeStrictHenselisationRetractMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginRetract
namespace GlobalTheory.KeyOriginRetract
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] (p : Polynomial R) :
    p ∈ GlobalTheory.KeyOriginCut.originIdeal R ↔ p.coeff 0 ∈ maximalIdeal R := by
  unfold GlobalTheory.KeyOriginCut.originIdeal
  constructor
  · intro hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
    rw [Polynomial.coeff_add]
    refine Ideal.add_mem _ ((Ideal.mem_map_C_iff.1 ha) 0) ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
    simp
  · intro hp
    have h1 : Polynomial.C (p.coeff 0) ∈ (maximalIdeal R).map (Polynomial.C : R →+* Polynomial R) :=
      Ideal.mem_map_of_mem _ hp
    have h2 : p - Polynomial.C (p.coeff 0) ∈ Ideal.span {(Polynomial.X : Polynomial R)} :=
      Ideal.mem_span_singleton.2 Polynomial.X_dvd_sub_C
    have := Submodule.add_mem_sup h1 h2
    simpa using this
end GlobalTheory.KeyOriginRetract
