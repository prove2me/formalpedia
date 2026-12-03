-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:21:17.576064+00:00
-- url     : https://prove2.me/submissions/547e4c20-cba4-4342-8330-21c209af58e0

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution {R : Type*} [CommRing R] (ϖ A B T N K C Dd : R) (hpr : Prime ϖ) (hK : IsUnit K)
    (hKe : K = T ^ 2 - (N + N + N + N)) (e1 : A ^ 2 - B ^ 2 * N = C * ϖ)
    (e2 : A * B + A * B + B ^ 2 * T = Dd * ϖ) : ϖ ∣ A ∧ ϖ ∣ B := by
  have h1 : ϖ ∣ B ^ 4 * K :=
    ⟨Dd * (B ^ 2 * T - (A * B + A * B)) + (C + C + C + C) * B ^ 2, by
      rw [hKe]
      linear_combination (B ^ 2 * T - (A * B + A * B)) * e2 + (B ^ 2 + B ^ 2 + B ^ 2 + B ^ 2) * e1⟩
  have h2 : ϖ ∣ B ^ 4 := by
    first
    | exact (hK.dvd_mul_right).1 h1
    | exact (IsUnit.dvd_mul_right hK).1 h1
    | (obtain ⟨u, rfl⟩ := hK; exact (Units.dvd_mul_right).1 h1)
  have hB : ϖ ∣ B := hpr.dvd_of_dvd_pow h2
  obtain ⟨b, rfl⟩ := hB
  exact ⟨hpr.dvd_of_dvd_pow (n := 2) ⟨C + ϖ * b ^ 2 * N, by linear_combination e1⟩,
    dvd_mul_right _ _⟩
end Formalism.L2.SG.Pf.LocUnramP
