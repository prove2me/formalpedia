-- Prove2me | solution 1 for GlobalTheory.EisRestrictDual.hE_firstColumn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:05:42.698876+00:00
-- url     : https://prove2.me/submissions/2e455302-2472-44af-b3bc-226877f68c51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
import Theorems.hex_ba.hex_60.Thm_GlobalTheory_EisRestrictDual_hE_mulVec
import Theorems.hex_52.hex_d9.Thm_GlobalTheory_EisRestrictDual_sig_single_dotProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
open GlobalTheory.EisMidHt (firstColumn)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
namespace GlobalTheory.EisRestrictDual
theorem _root_.solution {n r s : ℕ} (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) (Fin (r + 1)) E)
    (C : Matrix (Fin n) (Fin (s + 1)) E) :
    hE σ J (firstColumn A) (firstColumn C) = (Formalism.UG.cT (σ : E →+* E) A * J * C) 0 0 := by
  have := hE_mulVec σ J A C (Pi.single 0 1) (Pi.single 0 1)
  rw [sig_single_dotProduct, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  exact this
end GlobalTheory.EisRestrictDual
