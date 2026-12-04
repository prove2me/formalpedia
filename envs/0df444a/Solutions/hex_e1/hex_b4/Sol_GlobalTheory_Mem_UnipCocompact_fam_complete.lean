-- Prove2me | solution 1 for GlobalTheory.Mem.UnipCocompact.fam_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:52:59.183504+00:00
-- url     : https://prove2.me/submissions/351da03a-73f9-4947-8aa6-41be57a5430e

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Theorems.hex_7d.hex_d6.Thm_Formalism_LFunctionChainParameters_characterSumData_PB_ortho
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnipCocompact
variable {S : Type} [Ring S] {st : S →+ S}
variable {ι : Type} [Fintype ι] (ε : ι → S) (w : ι → ℤ)
variable {ε w}
variable {κ : Type} [Fintype κ]
namespace GlobalTheory.Mem.UnipCocompact
theorem _root_.solution (hm : ∀ x y, st (x * y) = st y * st x) {u : κ → S} (hu : OrthogonalIdempotents u)
    (h13 : ∀ i j, u i * st (u j) = 0) (h31 : ∀ i j, st (u i) * u j = 0) : CompleteOrthogonalIdempotents (fam st u) := by
  refine CompleteOrthogonalIdempotents.option ⟨?_, ?_⟩
  · rintro (j | j)
    · exact hu.idem j
    · exact (hm _ _).symm.trans (congrArg st (hu.idem j).eq)
  · rintro (i | i) (j | j) hij
    · exact hu.ortho fun e => hij (congrArg _ e)
    · exact h13 i j
    · exact h31 i j
    · refine (hm _ _).symm.trans ?_
      rw [hu.ortho (fun e => hij (congrArg _ e.symm)), map_zero]
end GlobalTheory.Mem.UnipCocompact
