-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Geo.kset_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:20:49.368494+00:00
-- url     : https://prove2.me/submissions/339d8070-297a-4de6-89b9-5ec33eb0e40a

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Geo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.IdBlocks2.UkEmb Formalism.L2.SG.Pf.IdBlocks2.TensIrr
namespace Formalism.L2.SG.Pf.IdBlocks2.Geo
theorem _root_.solution {k : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ Formalism.REAL.Kset (allPos k)) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 := by
  refine ⟨?_, ?_⟩
  · have h := Matrix.mem_unitaryGroup_iff'.mp hg.1
    rwa [Matrix.star_eq_conjTranspose] at h
  · have h := Matrix.mem_unitaryGroup_iff.mp hg.1
    rwa [Matrix.star_eq_conjTranspose] at h
end Formalism.L2.SG.Pf.IdBlocks2.Geo
