-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LocTr.val_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:51.398766+00:00
-- url     : https://prove2.me/submissions/b78119da-5b88-4579-9e51-7c513bac85ee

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
theorem solution (w : HeightOneSpectrum (𝓞 F)) (q : F) :
    Valued.v (q : w.adicCompletion F) = w.valuation F q := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold w.adicCompletion; try unfold w.valuation; first | rfl | simp_all | ring | omega | grind | aesop)
