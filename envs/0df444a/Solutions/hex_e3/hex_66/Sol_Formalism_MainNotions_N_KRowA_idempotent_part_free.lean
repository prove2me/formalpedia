-- Prove2me | solution 1 for Formalism.MainNotions.N.KRowA.idempotent_part_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:55:13.446155+00:00
-- url     : https://prove2.me/submissions/503e5bb8-880d-4f61-a3d3-37cd10195d24

import Definitions.hex_0b.hex_25.Def_Formalism_AdmissibleDesigns_RowTopOf
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_d3.hex_54.Def_Formalism_AdmissibleDesigns_IdempotentPartRepresentationAt
import Theorems.hex_00.hex_b2.Thm_Formalism_MainNotions_N_KRowA_idempotent_part_finite
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRowA
open Formalism.MainNotions.N.KHf Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.FIN Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X' d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra O (X' → Matrix d d (FractionRing O))}
namespace Formalism.MainNotions.N.KRowA
theorem _root_.solution [Module.Finite O R'] (e₁ : R') : Module.Free O (FirstSummandSubmodule O e₁) := by
  haveI := idempotent_part_finite (O := O) (R' := R') e₁
  haveI h1 : NoZeroSMulDivisors O (FractionRing O) := ⟨fun {c x} h => by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with hc | hx
    · exact Or.inl ((IsFractionRing.injective O (FractionRing O)) (by rw [hc, map_zero]))
    · exact Or.inr hx⟩
  haveI h2a : NoZeroSMulDivisors O (d → FractionRing O) := Pi.noZeroSMulDivisors _
  haveI h2 : NoZeroSMulDivisors O (Matrix d d (FractionRing O)) := Pi.noZeroSMulDivisors _
  haveI h3 : NoZeroSMulDivisors O (X' → Matrix d d (FractionRing O)) := Pi.noZeroSMulDivisors _
  haveI h4 : NoZeroSMulDivisors O R' := ⟨fun {c x} h => by
    have h' : c • (x : X' → Matrix d d (FractionRing O)) = 0 := congrArg Subtype.val h
    rcases smul_eq_zero.1 h' with hc | hx
    · exact Or.inl hc
    · exact Or.inr (Subtype.ext hx)⟩
  haveI h5 : NoZeroSMulDivisors O (FirstSummandSubmodule O e₁) := ⟨fun {c x} h => by
    have h' : c • (x : R') = 0 := congrArg Subtype.val h
    rcases smul_eq_zero.1 h' with hc | hx
    · exact Or.inl hc
    · exact Or.inr (Subtype.ext hx)⟩
  exact Module.free_of_finite_type_torsion_free'
end Formalism.MainNotions.N.KRowA
