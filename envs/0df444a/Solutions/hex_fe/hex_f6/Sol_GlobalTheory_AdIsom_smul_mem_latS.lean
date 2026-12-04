-- Prove2me | solution 1 for GlobalTheory.AdIsom.smul_mem_latS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:45:21.970892+00:00
-- url     : https://prove2.me/submissions/b98df8a4-4344-478f-8ac9-fd7e50ed9372

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
variable {F E ι R O : Type} [Field F] [CommRing E] [Algebra F E] [CommRing R] [Algebra F R] {S : Subring (E ⊗[F] R)}
  [CommRing O] [Algebra O E] (Λ : Submodule O (ι → E))
namespace GlobalTheory.AdIsom
theorem _root_.solution {a : E ⊗[F] R} (ha : a ∈ S) {x : ι → E ⊗[F] R} (hx : x ∈ Formalism.UG.latS R S Λ) :
    a • x ∈ Formalism.UG.latS R S Λ := (Formalism.UG.latS R S Λ).smul_mem (⟨a, ha⟩ : S) hx
end GlobalTheory.AdIsom
