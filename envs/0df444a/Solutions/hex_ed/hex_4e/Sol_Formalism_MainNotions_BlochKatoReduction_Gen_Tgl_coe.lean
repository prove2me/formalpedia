-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoReduction.Gen.Tgl_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:26:20.686571+00:00
-- url     : https://prove2.me/submissions/0a381496-a550-4c3f-bf7c-3fed3cbfbfea

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_a0.hex_ad.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuInf
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped ENNReal TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoReduction
open Formalism.MainNotions.BlochKatoReduction.Gen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} (bkP : BKPh X)
variable (X)
variable {X}
namespace Formalism.MainNotions.BlochKatoReduction.Gen
theorem _root_.solution (i : X.Tw) (s : X.Sig i) (g : GE N) :
    ((Tgl i s g : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)) =
      Tmat i s g := by
  show Matrix.scalar (Fin D.R.r) _ * _ = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  rfl
end Formalism.MainNotions.BlochKatoReduction.Gen
