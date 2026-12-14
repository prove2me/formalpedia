-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingLattice.phiRow_mul_P
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:47:28.407063+00:00
-- url     : https://prove2.me/submissions/f85ca9c8-87c8-4f5f-919e-82151d0cadf6

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_be.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbedding
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingLattice
variable {D : D7} {Y V : HSp D}
local notation "inc" => Formalism.UG.inclE (F := D.host.F) (E := D.host.E) (Formalism.L2.Herm.Af D.host.F)

theorem solution (d : HermitianOrthogonalExtensionData Y V 1 1) : phiRow d * frameMat V Y d.ι = 0 := by
  have cTmul : ∀ {m n p : Type} [Fintype n] (M : Matrix m n D.host.E) (N : Matrix n p D.host.E),
      Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (M * N) =
        Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) N *
          Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) M := by
    intro m n p _ M N
    simp only [Formalism.UG.cT, Matrix.map_mul, Matrix.transpose_mul]
  have cTcT : ∀ {m n : Type} (M : Matrix m n D.host.E),
      Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E)
        (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) M) = M := by
    intro m n M
    ext i j
    show star (star (M i j)) = M i j
    exact _root_.star_star (M i j)
  have cTzero : ∀ {m n : Type},
      Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (0 : Matrix m n D.host.E) = 0 := by
    intro m n
    ext i j
    show star (0 : D.host.E) = 0
    exact _root_.star_zero _
  have hG : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram = V.gram := by
    ext i j
    show star (V.hT (V.frame j) (V.frame i)) = V.hT (V.frame i) (V.frame j)
    exact V.herm.eq (V.frame j) (V.frame i)
  have key := congrArg (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E)) d.perp
  rw [cTmul, cTmul, cTcT, hG, cTzero, ← Matrix.mul_assoc] at key
  exact key
