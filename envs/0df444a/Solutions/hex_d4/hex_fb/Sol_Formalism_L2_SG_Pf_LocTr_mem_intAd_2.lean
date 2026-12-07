-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LocTr.mem_intAd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:34.853861+00:00
-- url     : https://prove2.me/submissions/1cc6ae33-b971-41a9-950c-5d44b386d24a

import Mathlib
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors WithZero
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocTr
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
theorem solution {a : Af F} : a ∈ Formalism.UG.intAd F ↔ ∀ w, Valued.v (a w) ≤ 1 := by 
  exact Iff.rfl
