-- Prove2me | solution 1 for GlobalTheory.RealPar.SqInt.isClosedEmbedding_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:16:09.737688+00:00
-- url     : https://prove2.me/submissions/81e8b33f-ffc9-484e-96f6-4f50d1e28d47

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_RealPar_BlockOrd_cov_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.SqInt
variable {p q n : ℕ}
namespace GlobalTheory.RealPar.SqInt
theorem _root_.solution (T : GrpData p q) :
    Topology.IsClosedEmbedding (fun x : T.G => (T.cov x, T.sq x)) := by
  refine ⟨T.emb, ?_⟩
  have : Set.range (fun x : T.G => (T.cov x, T.sq x)) =
      {z : GL (Ix p q) ℂ × ℂˣ | (z.1 : Mat p q)ᴴ * Jm p q * z.1 = Jm p q} ∩
        {z | (z.2 : ℂ) ^ 2 = (z.1 : Mat p q).det} := by
    ext ⟨g, w⟩
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx]
      exact ⟨T.cov_mem x, T.sq_sq x⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, -⟩ := T.bij g h1 w h2
      exact ⟨x, Prod.ext hx.1 hx.2⟩
  rw [this]
  have c1 : Continuous fun z : GL (Ix p q) ℂ × ℂˣ => (z.1 : Mat p q) := Units.continuous_val.comp continuous_fst
  have c2 : Continuous fun z : GL (Ix p q) ℂ × ℂˣ => (z.2 : ℂ) := Units.continuous_val.comp continuous_snd
  exact (isClosed_eq ((c1.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul c1) continuous_const).inter
    (isClosed_eq (c2.pow 2) c1.matrix_det)
end GlobalTheory.RealPar.SqInt
