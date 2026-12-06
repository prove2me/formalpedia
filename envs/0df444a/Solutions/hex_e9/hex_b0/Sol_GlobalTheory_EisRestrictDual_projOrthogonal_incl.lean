-- Prove2me | solution 1 for GlobalTheory.EisRestrictDual.projOrthogonal_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:05:41.285889+00:00
-- url     : https://prove2.me/submissions/21f83d7f-1a17-4e66-a39e-482788f0e012

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
import Theorems.hex_13.hex_c1.Thm_GlobalTheory_EisRestrictDual_projOrthogonal_apply
import Theorems.hex_7e.hex_e6.Thm_GlobalTheory_EisRestrict_mem_invariant_forms
import Theorems.hex_5a.hex_c7.Thm_P2M_GlobalTheory_EisRestrict___mem_4c46e7776b57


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
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)
namespace GlobalTheory.EisRestrictDual
theorem _root_.solution (u : Fin (dim σ J X Y) → E) : projOrthogonal σ J X Y (ι σ J X Y u) = ι σ J X Y u := by
  have h := ι_mem σ J X Y u
  rw [mem_invariant_forms] at h
  rw [projOrthogonal_apply, h.1, h.2, zero_smul, zero_smul, sub_zero, sub_zero]
end GlobalTheory.EisRestrictDual
