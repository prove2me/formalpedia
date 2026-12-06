-- Prove2me | solution 1 for GlobalTheory.T.symplectic_trace_basis_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:40.627482+00:00
-- url     : https://prove2.me/submissions/6ef849c9-3f18-4d61-ba05-a8989380087a

import Mathlib
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExistsStatement
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_ArchDualPair_dualPair
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n d : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (J' : Matrix (Fin d) (Fin d) E) (x y : Fin n → E) (x' y' : Fin d → E),
    form σ J x y = 1 → form σ J' y' x' = -1 → ∃ t : Fin (Module.finrank F E) → E, ∀ i j,
      symp (R := AF F) (cA σ) (-1) (incM F J) (incM F J')
        (inclR (F := F) (AF F) (Module.finBasis F E j) • Matrix.vecMulVec (incV F x) (incV F y'))
        (Matrix.vecMulVec (inclR (F := F) (AF F) (t i) • incV F y) (incV F x')) = if i = j then 1 else 0 := by
  first | exact @GlobalTheory.ArchDualPair.dualPair | exact GlobalTheory.ArchDualPair.dualPair | (intros; apply GlobalTheory.ArchDualPair.dualPair <;> assumption)
end _root_.GlobalTheory.T
